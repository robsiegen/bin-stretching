module

public import BinStretching.StartingAccountingSum

/-! # A finite lower bound on the number of low accounting levels

Quarter-bin averaging is eliminated algebraically. The only loss is the
explicit discrepancy of at most fifteen unmatched single-quarter bins.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem accountingLevel_single {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (b : Fin m) (single : (s.tag b).q1 = true) :
    (s.tag b).regular = true ∧ 3 - 3 * ε < accountingLevel ε s b ∧
      accountingLevel ε s b ≤ 4 - 4 * ε := by
  have size := (originalQuarter_spec ready b single).1
  cases tag : s.tag b <;> simp only [tag, Tag.q1] at single
  all_goals try contradiction
  all_goals simpa only [accountingLevel, tag, Tag.regular, true_and, ItemKind.Range] using size

theorem accountingLevel_pair {m : ℕ} {ε : ℝ} {s : State m}
    (b : Fin m) (pair : (s.tag b).q2 = true) :
    (s.tag b).regular = true ∧ accountingLevel ε s b = 6 - 6 * ε := by
  cases tag : s.tag b <;> simp_all [Tag.q2, Tag.regular, accountingLevel]

theorem accountingLevel_other_lower {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (b : Fin m) (regular : (s.tag b).regular = true)
    (notSingle : (s.tag b).q1 ≠ true) : 4 - 4 * ε ≤ accountingLevel ε s b := by
  cases tag : s.tag b <;> simp only [tag, Tag.regular, Tag.q1] at regular notSingle
  all_goals try contradiction
  all_goals simp only [accountingLevel, tag]
  · exact le_max_left _ _
  all_goals linarith [hε.1, hε.2]

noncomputable def lowLevelBins {m : ℕ} (ε : ℝ) (s : State m) : Finset (Fin m) :=
  Finset.univ.filter (fun b => (s.tag b).regular = true ∧ accountingLevel ε s b ≤ (9 - ε) / 2)

@[simp] theorem mem_lowLevelBins {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) :
    b ∈ lowLevelBins ε s ↔ (s.tag b).regular = true ∧ accountingLevel ε s b ≤ (9 - ε) / 2 := by
  simp [lowLevelBins]

theorem single_lowLevel {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (b : Fin m) (single : (s.tag b).q1 = true) :
    b ∈ lowLevelBins ε s := by
  have bound := accountingLevel_single ready b single
  exact (mem_lowLevelBins _ _ _).mpr ⟨bound.1, by linarith [bound.2.2, hε.1]⟩

theorem pair_not_lowLevel {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (b : Fin m) (pair : (s.tag b).q2 = true) : b ∉ lowLevelBins ε s := by
  intro low
  have level := ((mem_lowLevelBins _ _ _).mp low).2
  rw [(accountingLevel_pair b pair).2] at level
  linarith [hε.2]

theorem accountingLevel_low_lower {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (b : Fin m) :
    (if (s.tag b).regular then (9 - ε) / 2 else 0) -
      (if b ∈ lowLevelBins ε s then (9 - ε) / 2 - (4 - 4 * ε) else 0) -
      (if (s.tag b).q1 then 1 - ε else 0) +
      (if (s.tag b).q2 then (6 - 6 * ε) - (9 - ε) / 2 else 0) ≤
      if (s.tag b).regular then accountingLevel ε s b else 0 := by
  by_cases single : (s.tag b).q1 = true
  · have bounds := accountingLevel_single ready b single
    have low := single_lowLevel ready hε b single
    have noPair : (s.tag b).q2 ≠ true := by
      cases tag : s.tag b <;> simp_all [Tag.q1, Tag.q2]
    simp only [single, bounds.1, low, noPair, Bool.false_eq_true, ite_true, ite_false, add_zero]
    linarith [bounds.2.1]
  by_cases pair : (s.tag b).q2 = true
  · have bounds := accountingLevel_pair (ε := ε) b pair
    have high := pair_not_lowLevel hε b pair
    simp only [single, pair, bounds.1, high, Bool.false_eq_true, ite_true, ite_false, sub_zero, bounds.2]
    linarith
  by_cases regular : (s.tag b).regular = true
  · simp only [single, pair, regular, Bool.false_eq_true, ite_true, ite_false, sub_zero, add_zero]
    split_ifs with low
    · linarith [accountingLevel_other_lower hε b regular single]
    · have high : (9 - ε) / 2 < accountingLevel ε s b := by
        simpa only [mem_lowLevelBins, regular, true_and, not_le] using low
      simpa only [sub_zero] using high.le
  · have high : b ∉ lowLevelBins ε s := by simp [mem_lowLevelBins, regular]
    simp only [single, pair, regular, high, Bool.false_eq_true, ite_false, sub_zero, add_zero, le_refl]

theorem Result.quarter_count_bounds {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) :
    2 * count result.final.tag Tag.q2 ≤ count result.final.tag Tag.q1 ∧
      count result.final.tag Tag.q1 ≤ 2 * count result.final.tag Tag.q2 + 15 := by
  have balance := result.history.state.balanced
  change tagCount result.final.tag .halfQuarter ≤ 1 ∧
    count result.final.tag Tag.q1 + tagCount result.final.tag .halfQuarter ≤ 2 * count result.final.tag Tag.q2 + 15 ∧
    (0 < count result.final.tag Tag.q2 → 2 * count result.final.tag Tag.q2 + 12 ≤
      count result.final.tag Tag.q1 + tagCount result.final.tag .halfQuarter) at balance
  by_cases empty : count result.final.tag Tag.q2 = 0
  · omega
  · have positive := balance.2.2 (Nat.pos_of_ne_zero empty)
    omega

theorem Result.lowLevel_single_count {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) :
    count result.final.tag Tag.q1 ≤ (lowLevelBins ε result.final).card := by
  rw [← selected_card]
  apply Finset.card_le_card
  intro b member
  apply single_lowLevel result.history.state.ready hε
  simpa [selected] using member

theorem Result.lowLevel_volume_bound {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) :
    2 * (9 - ε) * count result.final.tag Tag.regular - 4 * regularLevelSum ε result.final - 60 * (1 - ε) ≤
      3 * (1 + 7 * ε) * (lowLevelBins ε result.final).card := by
  have total := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    accountingLevel_low_lower result.history.state.ready hε b)
  have lowSum : (∑ b : Fin m, if b ∈ lowLevelBins ε result.final then (9 - ε) / 2 - (4 - 4 * ε) else 0) =
      ((lowLevelBins ε result.final).card : ℝ) * ((9 - ε) / 2 - (4 - 4 * ε)) := by
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_tag_weight, lowSum] at total
  have upper : (count result.final.tag Tag.q1 : ℝ) ≤ 2 * count result.final.tag Tag.q2 + 15 := by
    exact_mod_cast result.quarter_count_bounds.2
  have pairs : 2 * (count result.final.tag Tag.q2 : ℝ) ≤ (lowLevelBins ε result.final).card := by
    exact_mod_cast result.quarter_count_bounds.1.trans (result.lowLevel_single_count hε)
  have paid := mul_le_mul_of_nonneg_right upper (show 0 ≤ 1 - ε by linarith [hε.2])
  have eliminated := mul_le_mul_of_nonneg_right pairs (show 0 ≤ (9 - ε) / 2 - (4 - 4 * ε) by linarith [hε.1])
  change _ - 4 * (∑ b, if (result.final.tag b).regular then accountingLevel ε result.final b else 0) - _ ≤ _
  nlinarith

theorem Result.lowLevel_count_of_volume {m : ℕ} {ε error : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε)
    (upper : regularLevelSum ε result.final ≤
      (3 + ε) * ((m : ℝ) - count result.final.tag Tag.heavyComplete) + error) :
    6 * (1 - ε) * ((m : ℝ) - count result.final.tag Tag.heavyComplete) -
      2 * (9 - ε) * tagCount result.final.tag .empty - 4 * error - 60 * (1 - ε) ≤
      3 * (1 + 7 * ε) * (lowLevelBins ε result.final).card := by
  have lower := result.lowLevel_volume_bound hε
  have partition : (count result.final.tag Tag.regular : ℝ) + count result.final.tag Tag.heavyComplete +
      tagCount result.final.tag .empty = m := by exact_mod_cast regular_heavy_empty_partition result.final.tag
  have regularCount : (count result.final.tag Tag.regular : ℝ) =
      (m : ℝ) - count result.final.tag Tag.heavyComplete - tagCount result.final.tag .empty := by linarith
  rw [regularCount] at lower
  nlinarith

end BinStretching.Starting
