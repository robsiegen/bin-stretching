module

public import BinStretching.FillUpEarlyOwnership
public import BinStretching.FillUpSeparatedGroups

/-! # The early empty bins require three bins and four large items per group -/

@[expose] public section

namespace BinStretching.RuleOne

open scoped BigOperators

theorem largePlus_ratio_ge_two {ε β : ℝ} (hε : Admissible ε)
    (lower : 4 - 4 * ε ≤ β) (upper : β ≤ (9 - ε) / 2) :
    2 ≤ (18 - 2 * ε) / β - 2 := by
  have positive : 0 < β := by linarith [hε.2]
  have ratio : 4 ≤ (18 - 2 * ε) / β := (le_div_iff₀ positive).mpr (by linarith)
  linarith

theorem Methods.early_group_bounds {ε : ℝ} (a : Methods ε)
    (beforeRatio : 2 ≤ HardKind.largePlusBefore.ratio ε (a.hard .largePlusBefore).β)
    (afterRatio : 2 ≤ HardKind.largePlusAfter.ratio ε (a.hard .largePlusAfter).β) :
    4 * ((a.ff .quarterMinus).state.opened / 4 : ℕ) + 2 * ((a.hard .largeMinus).state.schedule.outside : ℝ) +
      3 * ((a.hard .largePlusBefore).state.schedule.outside + (a.hard .largePlusAfter).state.schedule.outside : ℕ) ≤
      ∑ k, a.groupBinCharge k ∧
    3 * ((a.hard .largeMinus).state.schedule.outside : ℝ) +
      4 * ((a.hard .largePlusBefore).state.schedule.outside + (a.hard .largePlusAfter).state.schedule.outside : ℕ) ≤
      ∑ k, a.groupLargeCharge k := by
  have before := mul_le_mul_of_nonneg_right beforeRatio
    (Nat.cast_nonneg (α := ℝ) (a.hard .largePlusBefore).state.schedule.outside)
  have after := mul_le_mul_of_nonneg_right afterRatio
    (Nat.cast_nonneg (α := ℝ) (a.hard .largePlusAfter).state.schedule.outside)
  constructor
  all_goals simp only [Fintype.sum_sum_type, sum_ffKinds, sum_hardKinds, Methods.groupBinCharge,
    Methods.groupLargeCharge, Finset.sum_const_zero, zero_add, add_zero, Nat.cast_add]
  all_goals nlinarith [Nat.cast_nonneg (α := ℝ) (a.hard .quarterPlus).state.schedule.outside]

end BinStretching.RuleOne

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
open scoped BigOperators

theorem Result.early_largePlus_ratios {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (lowBeta : classes.betaInitial ≤ (9 - ε) / 2) :
    2 ≤ HardKind.largePlusBefore.ratio ε (result.final.prepared.state.layout.methods.hard .largePlusBefore).β ∧
      2 ≤ HardKind.largePlusAfter.ratio ε (result.final.prepared.state.layout.methods.hard .largePlusAfter).β := by
  constructor
  · apply largePlus_ratio_ge_two result.assumptions.admissible
    · simpa only [reduceCtorEq, ite_false] using
        (result.final.prepared.state.layout.methods.hard .largePlusBefore).beta_lower
    · rw [(result.final.prepared.hardReady .largePlusBefore).1]
      exact (betaTwo_bounds result.assumptions.admissible).2
  · apply largePlus_ratio_ge_two result.assumptions.admissible
    · simpa only [reduceCtorEq, ite_false] using
        (result.final.prepared.state.layout.methods.hard .largePlusAfter).beta_lower
    · rw [(result.final.prepared.hardReady .largePlusAfter).1]
      exact (betaThree_branchA lowBeta).le

theorem Result.early_empty_group_count {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (exhausted : Exhausted classes result.final.prepared.state)
    (lowBeta : classes.betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty)
    (separate : Disjoint classes.lowKinds classes.empty)
    (early : result.final.prepared.state.base.table.stage ≠ .four) :
    classes.empty.card ≤ (result.final.prepared.state.layout.methods.hard .largePlusBefore).state.schedule.outside +
      (result.final.prepared.state.layout.methods.hard .largePlusAfter).state.schedule.outside + 2 := by
  have coverage := result.grouped_empty_coverage exhausted barrier witness notPair nonempty
  rw [result.early_family_empty_inter lowBeta barrier witness nonempty separate early (.inl .quarterMinus) trivial,
    Finset.card_empty, zero_add, sum_hardKinds,
    result.early_family_empty_inter lowBeta barrier witness nonempty separate early (.inr (.inl .quarterPlus)) trivial,
    result.early_family_empty_inter lowBeta barrier witness nonempty separate early (.inr (.inl .largeMinus)) trivial] at coverage
  simp only [Finset.card_empty, zero_add, Layout.owned] at coverage
  have before := result.hard_empty_count barrier witness nonempty .largePlusBefore
  have after := result.hard_empty_count barrier witness nonempty .largePlusAfter
  omega

end BinStretching.FillUpPolicy
