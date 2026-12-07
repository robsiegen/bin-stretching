module

public import BinStretching.StartingFallbackNice

/-! # Threat bounds and the First Fit exception bound survive fallback -/

@[expose] public section

namespace BinStretching.Starting.Fallback

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem Core.blocked_card {m : ℕ} {ε threshold : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (above : 6 - 2 * ε ≤ threshold) :
    (Finset.univ.filter (fun b => threshold < s.raw.assigned b)).card + tagCount s.raw.tag .niceOne ≤ m := by
  have each : ∀ b : Fin m, (if threshold < s.raw.assigned b then 1 else 0) +
      (if s.raw.tag b == Tag.niceOne then 1 else 0) ≤ (1 : ℕ) := by
    intro b
    by_cases nice : s.raw.tag b = .niceOne
    · have bound := (core.niceOne_assigned b nice).2
      have notAbove : ¬threshold < s.raw.assigned b := by linarith
      simp [nice, notAbove]
    · simp [nice]; split_ifs <;> omega
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun b _ => each b)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.card_filter, tagCount, count] using bound

theorem Core.big_threat_assigned {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (support : Supported ε past s) (feasible : ListFeasible m past) :
    weightThreat m (bigWeight ε) past ≤ m - (Finset.univ.filter (fun b => 8 - 8 * ε < s.raw.assigned b)).card := by
  have cards := core.blocked_card (by linarith [hε.2] : 6 - 2 * ε ≤ 8 - 8 * ε)
  rcases core.blocking_budget hε support with big | large
  · apply weightThreat_bound feasible hε _ (Or.inr (Or.inl rfl))
    omega
  · apply (bigThreat_le_largeThreat hε feasible).trans
    apply weightThreat_bound feasible hε _ (Or.inr (Or.inr rfl))
    omega

theorem Core.top_threat_assigned {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (support : Supported ε past s) (feasible : ListFeasible m past) :
    weightThreat m (topWeight ε) past ≤ m - (Finset.univ.filter (fun b => 6 - 2 * ε < s.raw.assigned b)).card := by
  have cards := core.blocked_card (le_refl (6 - 2 * ε))
  apply (topThreat_le_bigThreat hε feasible).trans
  rcases core.blocking_budget hε support with big | large
  · apply weightThreat_bound feasible hε _ (Or.inr (Or.inl rfl))
    omega
  · apply (bigThreat_le_largeThreat hε feasible).trans
    apply weightThreat_bound feasible hε _ (Or.inr (Or.inr rfl))
    omega

theorem Core.global_firstFit_exceptions {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) :
    (Finset.univ.filter (fun b => 8 - 8 * ε < s.raw.assigned b ∧ s.raw.assigned b ≤ 9 - ε)).card ≤ 2 := by
  have subset : Finset.univ.filter (fun b => 8 - 8 * ε < s.raw.assigned b ∧ s.raw.assigned b ≤ 9 - ε) ⊆
      selected s.raw.tag Tag.half ∪ selected s.raw.tag (· == Tag.large) := by
    intro b member
    have bound := (Finset.mem_filter.mp member).2
    by_cases half : (s.raw.tag b).half = true
    · exact Finset.mem_union_left _ (by simp [selected, half])
    by_cases large : s.raw.tag b = .large
    · exact Finset.mem_union_right _ (by simp [selected, large])
    have nice : s.raw.tag b ≠ .niceOne := by
      intro eq
      have upper := (core.niceOne_assigned b eq).2
      linarith [hε.2]
    have lower := (charged_volume_above_nine hε _ (core.bin_four hε b (Bool.eq_false_iff.mpr half) large nice)).trans_le (core.charged b)
    exact False.elim (not_lt_of_ge bound.2 lower)
  have bound := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  rw [selected_card, selected_card] at bound
  have half := core.middle.1
  have large := core.middle.2
  change _ ≤ count s.raw.tag Tag.half + tagCount s.raw.tag .large at bound
  omega

theorem Core.firstFitFor_exceptions {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (heavyBins : Finset (Fin m)) :
    (Finset.univ.filter (fun i => firstFitOtherFor ε s.raw heavyBins i ≤ 9 - ε)).card ≤ 2 := by
  have same := filter_card_subsetIndex s.raw.assigned (firstFitIgnoredFor ε s.raw heavyBins)
    (fun b => s.raw.assigned b ≤ 9 - ε)
  change (Finset.univ.filter (fun i => (fun b => s.raw.assigned b ≤ 9 - ε)
    (subsetIndex s.raw.assigned (firstFitIgnoredFor ε s.raw heavyBins) i))).card ≤ 2
  rw [same]
  apply le_trans (Finset.card_le_card ?_) (core.global_firstFit_exceptions hε)
  intro b member
  simp only [firstFitIgnoredFor, Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
  exact ⟨member.1.2, member.2⟩

theorem Ledger.firstFitInitial_bounds {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (ledger : Ledger ε past s) (i : Fin (firstFitEligible ε s.raw).card) :
    0 ≤ firstFitInitial ε s.raw i ∧ firstFitInitial ε s.raw i ≤ 8 - 8 * ε :=
  ⟨ledger.account.1 _, (Finset.mem_filter.mp (subsetIndex_mem s.raw.assigned _ i)).2⟩

end BinStretching.Starting.Fallback
