module

public import BinStretching.FillUpLowOnlyOwnership
public import BinStretching.FillUpEarlyCounts

/-! # The finite high-beta empty-bin and weighted group bounds -/

@[expose] public section

namespace BinStretching.RuleOne

open scoped BigOperators

theorem largePlus_ratio_scaled {ε β β₀ : ℝ} (hε : Admissible ε)
    (lower : 4 - 4 * ε ≤ β) (upper : β ≤ β₀) :
    18 - 2 * ε ≤ β₀ * ((18 - 2 * ε) / β - 2 + 2) := by
  have positive : 0 < β := by linarith [hε.2]
  have quotient : 0 ≤ (18 - 2 * ε) / β := div_nonneg (by linarith [hε.2]) positive.le
  have scaled := mul_le_mul_of_nonneg_right upper quotient
  have identity := div_mul_cancel₀ (18 - 2 * ε) positive.ne'
  nlinarith only [scaled, identity]

theorem Methods.highBeta_group_bound {ε β : ℝ} (a : Methods ε) (hε : Admissible ε)
    (lower : (9 - ε) / 2 ≤ β) (upper : β ≤ 6 - 6 * ε)
    (beforeRatio : 18 - 2 * ε ≤ β * (HardKind.largePlusBefore.ratio ε (a.hard .largePlusBefore).β + 2))
    (afterRatio : 18 - 2 * ε ≤ β * (HardKind.largePlusAfter.ratio ε (a.hard .largePlusAfter).β + 2)) :
    8 * β * ((a.hard .largeMinus).state.schedule.outside + ((a.ff .quarterMinus).state.opened / 4 : ℕ) : ℕ) +
      5 * (18 - 2 * ε) * ((a.hard .quarterPlus).state.schedule.outside +
        (a.hard .largePlusBefore).state.schedule.outside + (a.hard .largePlusAfter).state.schedule.outside : ℕ) ≤
      (18 - 2 * ε) * (∑ k, a.groupBinCharge k) + (6 * β - (18 - 2 * ε)) * (∑ k, a.groupLargeCharge k) := by
  have before := mul_le_mul_of_nonneg_right beforeRatio
    (Nat.cast_nonneg (α := ℝ) (a.hard .largePlusBefore).state.schedule.outside)
  have after := mul_le_mul_of_nonneg_right afterRatio
    (Nat.cast_nonneg (α := ℝ) (a.hard .largePlusAfter).state.schedule.outside)
  have minus := mul_nonneg (show 0 ≤ 10 * β - (18 - 2 * ε) by linarith [hε.2])
    (Nat.cast_nonneg (α := ℝ) (a.hard .largeMinus).state.schedule.outside)
  have quarter := mul_nonneg (show 0 ≤ 4 * (18 - 2 * ε) - 8 * β by linarith [hε.1])
    (Nat.cast_nonneg (α := ℝ) ((a.ff .quarterMinus).state.opened / 4))
  simp only [Fintype.sum_sum_type, sum_ffKinds, sum_hardKinds, Methods.groupBinCharge,
    Methods.groupLargeCharge, Finset.sum_const_zero, zero_add, add_zero, Nat.cast_add]
  nlinarith only [before, after, minus, quarter]

end BinStretching.RuleOne

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Result.low_empty_group_count {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (exhausted : Exhausted classes result.final.prepared.state)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty)
    (separate : Disjoint classes.lowKinds classes.empty)
    (early : result.final.prepared.state.base.table.stage ≠ .four) :
    classes.empty.card ≤ (result.final.prepared.state.layout.methods.hard .quarterPlus).state.schedule.outside +
      (result.final.prepared.state.layout.methods.hard .largePlusBefore).state.schedule.outside +
      (result.final.prepared.state.layout.methods.hard .largePlusAfter).state.schedule.outside + 3 := by
  have coverage := result.grouped_empty_coverage exhausted barrier witness notPair nonempty
  rw [result.low_family_empty_inter barrier witness nonempty separate early (.inl .quarterMinus) trivial,
    Finset.card_empty, zero_add, sum_hardKinds,
    result.low_family_empty_inter barrier witness nonempty separate early (.inr (.inl .largeMinus)) trivial] at coverage
  simp only [Finset.card_empty, Layout.owned] at coverage
  have quarter := result.hard_empty_count barrier witness nonempty .quarterPlus
  have before := result.hard_empty_count barrier witness nonempty .largePlusBefore
  have after := result.hard_empty_count barrier witness nonempty .largePlusAfter
  omega


theorem Result.highBeta_largePlus_ratios {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (highBeta : (9 - ε) / 2 < classes.betaInitial) :
    18 - 2 * ε ≤ classes.betaInitial *
      (HardKind.largePlusBefore.ratio ε (result.final.prepared.state.layout.methods.hard .largePlusBefore).β + 2) ∧
    18 - 2 * ε ≤ classes.betaInitial *
      (HardKind.largePlusAfter.ratio ε (result.final.prepared.state.layout.methods.hard .largePlusAfter).β + 2) := by
  constructor
  · apply largePlus_ratio_scaled result.assumptions.admissible
    · simpa only [reduceCtorEq, ite_false] using
        (result.final.prepared.state.layout.methods.hard .largePlusBefore).beta_lower
    · rw [(result.final.prepared.hardReady .largePlusBefore).1]
      exact (betaTwo_bounds result.assumptions.admissible).2.trans highBeta.le
  · apply largePlus_ratio_scaled result.assumptions.admissible
    · simpa only [reduceCtorEq, ite_false] using
        (result.final.prepared.state.layout.methods.hard .largePlusAfter).beta_lower
    · rw [(result.final.prepared.hardReady .largePlusAfter).1]
      exact (betaThree_branchB highBeta).le

end BinStretching.FillUpPolicy
