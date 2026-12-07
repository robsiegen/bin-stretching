module

public import BinStretching.StartingChargedVolume

/-! # Every complete bin has assigned volume above nine minus epsilon -/

@[expose] public section

namespace BinStretching.Starting

theorem charged_weight_bound {ε : ℝ} (hε : Admissible ε) (xs : List ℝ) :
    (((xs.map (bigWeight ε)).sum : ℝ) * (9 - ε) ≤ 4 * (xs.map (chargedSize ε)).sum) ∧
      (0 < (xs.map (bigWeight ε)).sum →
        ((xs.map (bigWeight ε)).sum : ℝ) * (9 - ε) < 4 * (xs.map (chargedSize ε)).sum) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    by_cases small : x ≤ 5 + ε
    · have weight : bigWeight ε x = 0 := by simp [bigWeight, bigHalfWeight, small]
      have size : chargedSize ε x = 0 := by simp [chargedSize, not_lt.mpr small]
      simpa only [List.map_cons, List.sum_cons, weight, size, zero_add] using ih
    · have density : (bigWeight ε x : ℝ) * (9 - ε) < 4 * x := by
        unfold bigWeight bigHalfWeight
        split_ifs <;> norm_num <;> linarith [hε.1]
      have size : chargedSize ε x = x := by simp [chargedSize, lt_of_not_ge small]
      simp only [List.map_cons, List.sum_cons, size, Nat.cast_add]
      have strict : ((bigWeight ε x : ℝ) + (rest.map (bigWeight ε)).sum) * (9 - ε) <
          4 * (x + (rest.map (chargedSize ε)).sum) := by linarith [ih.1]
      exact ⟨strict.le, fun _ => strict⟩

theorem charged_volume_above_nine {ε : ℝ} (hε : Admissible ε) (xs : List ℝ)
    (weight : 4 ≤ (xs.map (bigWeight ε)).sum) : 9 - ε < (xs.map (chargedSize ε)).sum := by
  have strict := (charged_weight_bound hε xs).2 (by omega)
  have realWeight : (4 : ℝ) ≤ (xs.map (bigWeight ε)).sum := by exact_mod_cast weight
  nlinarith [hε.2]

theorem Result.complete_assigned_above_nine {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (b : Fin m)
    (complete : (result.final.tag b).completeBin = true) : 9 - ε < result.final.assigned b := by
  have units := (result.history.state.ready.contents b).big_units hε
  have weight : 4 ≤ ((result.final.virtual b).map (bigWeight ε)).sum := by
    cases tag : result.final.tag b <;> simp_all [Tag.completeBin, Tag.bigUnits]; omega
  exact (charged_volume_above_nine hε _ weight).trans_le (result.charged_volume hε b)

theorem Result.global_firstFit_exceptions {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) :
    (Finset.univ.filter (fun b => 8 - 8 * ε < result.final.assigned b ∧ result.final.assigned b ≤ 9 - ε)).card ≤ 2 := by
  classical
  apply le_trans (Finset.card_le_card ?_) (result.firstFit_assigned_exceptions hε)
  intro b member
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
  refine ⟨?_, member⟩
  apply Bool.eq_false_iff.mpr
  intro complete
  exact not_lt_of_ge member.2 (result.complete_assigned_above_nine hε b complete)




end BinStretching.Starting
