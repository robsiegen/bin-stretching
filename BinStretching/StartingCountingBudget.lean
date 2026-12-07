module

public import BinStretching.StartingMarkedLevels

/-! # An empty-bin bound at the actual transition checkpoint -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem accountingLevel_regular_lower {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (b : Fin m) :
    (if (s.tag b).regular then 4 - 4 * ε else 0) -
      (if (s.tag b).q1 then 1 - ε else 0) + (if (s.tag b).q2 then 2 - 2 * ε else 0) ≤
      if (s.tag b).regular then accountingLevel ε s b else 0 := by
  by_cases single : (s.tag b).q1 = true
  · have bounds := accountingLevel_single ready b single
    have noPair : (s.tag b).q2 ≠ true := by
      cases tag : s.tag b <;> simp_all [Tag.q1, Tag.q2]
    simp only [single, bounds.1, noPair, Bool.false_eq_true, ite_true, ite_false, add_zero]
    linarith [bounds.2.1]
  by_cases pair : (s.tag b).q2 = true
  · have bounds := accountingLevel_pair (ε := ε) b pair
    simp only [single, pair, bounds.1, Bool.false_eq_true, ite_true, ite_false, sub_zero, bounds.2]
    linarith
  by_cases regular : (s.tag b).regular = true
  · simpa only [single, pair, regular, Bool.false_eq_true, ite_true, ite_false, sub_zero, add_zero]
      using accountingLevel_other_lower hε b regular single
  · simp only [single, pair, regular, Bool.false_eq_true, ite_false, sub_zero, add_zero, le_refl]

theorem Result.regularLevelSum_lower {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) :
    (4 - 4 * ε) * count result.final.tag Tag.regular - 15 * (1 - ε) ≤
      regularLevelSum ε result.final := by
  have total := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    accountingLevel_regular_lower result.history.state.ready hε b)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_tag_weight] at total
  have balance : (count result.final.tag Tag.q1 : ℝ) ≤ 2 * count result.final.tag Tag.q2 + 15 := by
    exact_mod_cast result.quarter_count_bounds.2
  have paid := mul_le_mul_of_nonneg_right balance (show 0 ≤ 1 - ε by linarith [hε.2])
  unfold regularLevelSum
  nlinarith

theorem Checkpoint.empty_count_budget {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (low : 0 < count checkpoint.final.tag Tag.lowStart) :
    (1 - 5 * ε) * ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete) ≤
      (4 - 4 * ε) * tagCount checkpoint.final.tag .empty + 1007 := by
  have lower := checkpoint.prefixResult.regularLevelSum_lower hε
  have upper := checkpoint.accounting_level_budget hε low
  change (4 - 4 * ε) * count checkpoint.final.tag Tag.regular - 15 * (1 - ε) ≤
    regularLevelSum ε checkpoint.final at lower
  have partition : (count checkpoint.final.tag Tag.regular : ℝ) + count checkpoint.final.tag Tag.heavyComplete +
      tagCount checkpoint.final.tag .empty = m := by exact_mod_cast regular_heavy_empty_partition checkpoint.final.tag
  have regularCount : (count checkpoint.final.tag Tag.regular : ℝ) =
      (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete - tagCount checkpoint.final.tag .empty := by linarith
  rw [regularCount] at lower
  nlinarith [hε.1]

end BinStretching.Starting
