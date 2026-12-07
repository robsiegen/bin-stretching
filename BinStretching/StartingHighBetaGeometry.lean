module

public import BinStretching.StartingHighBetaOrder

/-! # A finite high-beta accounting bound at the actual starting checkpoint -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem accountingLevel_highBeta_lower {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε s).betaInitial) (b : Fin m) :
    (if (s.tag b).regular then (fillUpClasses ε s).betaInitial else 0) -
      (if b ∈ originalMarks ε s then (fillUpClasses ε s).betaInitial - (9 - ε) / 2 else 0) -
      (if b ∈ lowLevelBins ε s then (9 - ε) / 2 - (4 - 4 * ε) else 0) -
      (if (s.tag b).q1 then 1 - ε else 0) +
      (if (s.tag b).q2 then (6 - 6 * ε) - (fillUpClasses ε s).betaInitial else 0) ≤
      if (s.tag b).regular then accountingLevel ε s b else 0 := by
  by_cases single : (s.tag b).q1 = true
  · have bounds := accountingLevel_single ready b single
    have low := single_lowLevel ready hε b single
    have marked := lowLevel_originalMarks ready hε highBeta low
    have noPair : (s.tag b).q2 ≠ true := by cases tag : s.tag b <;> simp_all [Tag.q1, Tag.q2]
    simp only [single, bounds.1, low, marked, noPair, Bool.false_eq_true, ite_true, ite_false, add_zero]
    linarith [bounds.2.1]
  by_cases pair : (s.tag b).q2 = true
  · have bounds := accountingLevel_pair (ε := ε) b pair
    have high := pair_not_lowLevel hε b pair
    simp only [single, pair, bounds.1, high, Bool.false_eq_true, ite_true, ite_false, sub_zero, bounds.2]
    split_ifs <;> linarith
  by_cases regular : (s.tag b).regular = true
  · simp only [single, pair, regular, Bool.false_eq_true, ite_true, ite_false, sub_zero, add_zero]
    by_cases low : b ∈ lowLevelBins ε s
    · have marked := lowLevel_originalMarks ready hε highBeta low
      simp only [low, marked, ite_true]
      linarith [accountingLevel_other_lower hε b regular single]
    · have high : (9 - ε) / 2 < accountingLevel ε s b := by
        simpa only [mem_lowLevelBins, regular, true_and, not_le] using low
      simp only [low, ite_false, sub_zero]
      split_ifs with marked
      · linarith
      · simpa only [sub_zero] using unmarked_accounting_lower ready hε highBeta b regular marked
  · have high : b ∉ lowLevelBins ε s := by simp [mem_lowLevelBins, regular]
    have unmarked : b ∉ originalMarks ε s := fun marked => regular (originalMarks_regular ε s b marked)
    simp only [single, pair, regular, high, unmarked, Bool.false_eq_true, ite_false, sub_zero, add_zero, le_refl]

theorem Result.highBeta_volume_bound {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε result.final).betaInitial)
    (enough : tagCount result.final.tag .empty ≤ count result.final.tag Tag.regular) :
    (fillUpClasses ε result.final).betaInitial * count result.final.tag Tag.regular -
      ((fillUpClasses ε result.final).betaInitial - (9 - ε) / 2) * tagCount result.final.tag .empty -
      ((fillUpClasses ε result.final).betaInitial - 3 + 11 * ε) / 2 * (lowLevelBins ε result.final).card - 15 ≤
      regularLevelSum ε result.final := by
  have total := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    accountingLevel_highBeta_lower result.history.state.ready hε highBeta b)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_tag_weight,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    originalMarks_count, min_eq_left enough] at total
  have balance : (count result.final.tag Tag.q1 : ℝ) ≤ 2 * count result.final.tag Tag.q2 + 15 := by
    exact_mod_cast result.quarter_count_bounds.2
  have singles : (count result.final.tag Tag.q1 : ℝ) ≤ (lowLevelBins ε result.final).card := by
    exact_mod_cast result.lowLevel_single_count hε
  have cap := fillUpClasses_beta_bound result.final hε
  have correction := mul_le_mul_of_nonneg_right balance
    (show 0 ≤ (6 - 6 * ε) - (fillUpClasses ε result.final).betaInitial by linarith)
  have lowPaid := mul_le_mul_of_nonneg_right singles
    (show 0 ≤ (fillUpClasses ε result.final).betaInitial - (4 - 4 * ε) by linarith [hε.1])
  unfold regularLevelSum
  nlinarith [hε.1, hε.2]

theorem Checkpoint.highBeta_geometry {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (low : 0 < count checkpoint.final.tag Tag.lowStart)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε checkpoint.final).betaInitial)
    (enough : tagCount checkpoint.final.tag .empty ≤ count checkpoint.final.tag Tag.regular) :
    2 * ((fillUpClasses ε checkpoint.final).betaInitial - (3 + ε)) *
      ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete) ≤
      ((fillUpClasses ε checkpoint.final).betaInitial - 3 + 11 * ε) * (lowLevelBins ε checkpoint.final).card +
      (4 * (fillUpClasses ε checkpoint.final).betaInitial - (9 - ε)) * tagCount checkpoint.final.tag .empty + 2014 := by
  have lower := checkpoint.prefixResult.highBeta_volume_bound hε highBeta enough
  have upper := checkpoint.accounting_level_budget hε low
  change (fillUpClasses ε checkpoint.final).betaInitial * count checkpoint.final.tag Tag.regular -
    ((fillUpClasses ε checkpoint.final).betaInitial - (9 - ε) / 2) * tagCount checkpoint.final.tag .empty -
    ((fillUpClasses ε checkpoint.final).betaInitial - 3 + 11 * ε) / 2 * (lowLevelBins ε checkpoint.final).card - 15 ≤
    regularLevelSum ε checkpoint.final at lower
  have partition : (count checkpoint.final.tag Tag.regular : ℝ) + count checkpoint.final.tag Tag.heavyComplete +
      tagCount checkpoint.final.tag .empty = m := by exact_mod_cast regular_heavy_empty_partition checkpoint.final.tag
  have regularCount : (count checkpoint.final.tag Tag.regular : ℝ) =
      (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete - tagCount checkpoint.final.tag .empty := by linarith
  rw [regularCount] at lower
  nlinarith

end BinStretching.Starting
