module

public import BinStretching.FillUpEarlyStageCounts
public import BinStretching.StartingLiveLowBins

/-! # The early empty-bin weight bound comes from the actual large-plus method -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Result.fillUp_beforeThree_empty_weight {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (early : stageRank fill.final.prepared.state.base.table.stage ≤ 1)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε result.final).lowKinds) :
    (18 - 2 * ε) * tagCount result.final.tag .empty ≤
      betaTwo ε (fillUpClasses ε result.final).betaInitial * ((m : ℝ) - count result.final.tag Tag.heavyComplete) + 48 := by
  have separate : Disjoint (liveClasses ε result.final).lowKinds (liveClasses ε result.final).empty := by
    apply Finset.disjoint_left.mpr
    intro b low empty
    exact liveLowKinds_not_empty _ _ _ low empty
  have coverage := fill.beforeThree_empty_group_count exhausted barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind) separate early
  rw [result.liveClasses_empty_card, fillUpClasses_empty_count] at coverage
  have coverageReal : (tagCount result.final.tag .empty : ℝ) ≤
      (fill.final.prepared.state.layout.methods.hard .largePlusBefore).state.schedule.outside + 1 := by exact_mod_cast coverage
  have lower := fill.final.prepared.state.layout.methods.before_large_weight_bound hε
  have weight := result.fillUp_group_weight_inequality hε initialΦ fill feasible
  have beforeBound : (HardKind.largePlusBefore.ratio ε
        (fill.final.prepared.state.layout.methods.hard .largePlusBefore).β + 2) *
      ((fill.final.prepared.state.layout.methods.hard .largePlusBefore).state.schedule.outside : ℝ) ≤
      (m : ℝ) - count result.final.tag Tag.heavyComplete + 20 / 3 := by
    linarith [Nat.cast_nonneg (α := ℝ) fill.final.prepared.state.largeSourceCount,
      Nat.cast_nonneg (α := ℝ) (fill.final.prepared.state.layout.methods.ff .quarter).state.opened]
  have betaBounds := betaTwo_bounds (β₀ := (fillUpClasses ε result.final).betaInitial) hε
  have positive : 0 < betaTwo ε (fillUpClasses ε result.final).betaInitial := by linarith [hε.2]
  have identity : betaTwo ε (fillUpClasses ε result.final).betaInitial *
      (HardKind.largePlusBefore.ratio ε (fill.final.prepared.state.layout.methods.hard .largePlusBefore).β + 2) =
      18 - 2 * ε := by
    rw [(fill.final.prepared.hardReady .largePlusBefore).1]
    change betaTwo ε (fillUpClasses ε result.final).betaInitial *
      ((18 - 2 * ε) / betaTwo ε (fillUpClasses ε result.final).betaInitial - 2 + 2) = _
    rw [sub_add_cancel, mul_div_cancel₀ _ positive.ne']
  have weighted := mul_le_mul_of_nonneg_left beforeBound positive.le
  have charged := congrArg (fun z : ℝ => z *
    ((fill.final.prepared.state.layout.methods.hard .largePlusBefore).state.schedule.outside : ℝ)) identity
  have covered := mul_le_mul_of_nonneg_left coverageReal (show 0 ≤ 18 - 2 * ε by linarith [hε.2])
  nlinarith only [weighted, charged, covered, betaBounds.2, hε.1]

end BinStretching.Starting
