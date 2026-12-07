module

public import BinStretching.FillUpEarlyStageOpening
public import BinStretching.FillUpEarlyCounts

/-! # Early-stage empty-bin ownership and its finite counting consequence -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

 theorem ownershipAvoids_inter_empty {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {families : Family → Prop} {bins : Finset (Fin m)} {s : State m ε ignored}
    (avoid : OwnershipAvoids families bins s) (kind : Family) (selected : families kind) :
    bins ∩ s.layout.owned kind = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b member
  obtain ⟨bin, owned⟩ := Finset.mem_inter.mp member
  exact avoid kind selected b owned bin


theorem Result.beforeThree_empty_group_count {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (exhausted : Exhausted classes result.final.prepared.state)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty)
    (separate : Disjoint classes.lowKinds classes.empty)
    (early : stageRank result.final.prepared.state.base.table.stage ≤ 1) :
    classes.empty.card ≤ (result.final.prepared.state.layout.methods.hard .largePlusBefore).state.schedule.outside + 1 := by
  have beyond := result.empty_beyond barrier witness nonempty
  have avoid := result.bounded_stage_avoidance barrier EarlyEmptyFamily classes.empty 1
    (fun s firstUse x ordered witness early => dispatch_beforeThree_avoids_early _ _ _ _ _ _ _
      result.assumptions.admissible ordered witness beyond separate early)
    witness early
  have late := result.bounded_stage_avoidance barrier LatePlusFamily classes.empty 1
    (fun s firstUse x _ _ early => dispatch_beforeThree_avoids_latePlus _ _ _ _ _ _ _ early) witness early
  have coverage := result.grouped_empty_coverage exhausted barrier witness notPair nonempty
  rw [ownershipAvoids_inter_empty avoid (.inl .quarterMinus) trivial, sum_hardKinds,
    ownershipAvoids_inter_empty avoid (.inr (.inl .quarterPlus)) trivial,
    ownershipAvoids_inter_empty avoid (.inr (.inl .largeMinus)) trivial,
    ownershipAvoids_inter_empty late (.inr (.inl .largePlusAfter)) trivial] at coverage
  simp only [Finset.card_empty, zero_add, add_zero, Layout.owned] at coverage
  exact coverage.trans (result.hard_empty_count barrier witness nonempty .largePlusBefore)

end BinStretching.FillUpPolicy

namespace BinStretching.RuleOne

open scoped BigOperators

theorem Methods.before_large_weight_bound {ε : ℝ} (a : Methods ε) (hε : Admissible ε) :
    (HardKind.largePlusBefore.ratio ε (a.hard .largePlusBefore).β + 2) *
      ((a.hard .largePlusBefore).state.schedule.outside : ℝ) ≤ ∑ k, a.groupLargeCharge k := by
  have ratio := largePlus_ratio_bounds hε
    (by simpa only [reduceCtorEq, ite_false] using (a.hard .largePlusAfter).beta_lower) (a.hard .largePlusAfter).beta_upper
  have after := mul_nonneg (show 0 ≤ HardKind.largePlusAfter.ratio ε (a.hard .largePlusAfter).β + 2 by
    change 0 ≤ (18 - 2 * ε) / (a.hard .largePlusAfter).β - 2 + 2
    linarith [ratio.1]) (Nat.cast_nonneg (α := ℝ) (a.hard .largePlusAfter).state.schedule.outside)
  simp only [Fintype.sum_sum_type, sum_hardKinds, Methods.groupLargeCharge,
    Finset.sum_const_zero, zero_add, add_zero]
  linarith [Nat.cast_nonneg (α := ℝ) (a.hard .largeMinus).state.schedule.outside]

end BinStretching.RuleOne
