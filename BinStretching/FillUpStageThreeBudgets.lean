module

public import BinStretching.FillUpEarlyCounts
public import BinStretching.FillUpStageThreeTargets
public import BinStretching.FillUpFundingRemainder

/-! # The finite Stage-3A bin, weight and coverage bounds come from the execution -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Result.fillUp_stageThreeA_coverage {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (three : fill.final.prepared.state.base.table.stage = .three)
    (lowBeta : (fillUpClasses ε result.final).betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε result.final).lowKinds)
    (large : 91 ≤ m - count result.final.tag Tag.heavyComplete) :
    tagCount result.final.tag .empty ≤ fill.final.prepared.state.largeSourceCount +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      (fill.final.prepared.state.layout.methods.hard .largeMinus).state.schedule.outside +
      (fill.final.prepared.state.layout.methods.ff .quarterMinus).state.opened / 4 + 18 := by
  obtain ⟨unmarked, beyond, touched⟩ := result.fillUp_stageThreeA_marked_targets hε initialΦ fill three lowBeta barrier witness kind
  have groups := fill.low_group_count barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind)
    (liveUsableMarked ε result.final) beyond (liveUsableMarked_disjoint_empty _ _)
    (liveUsableMarked_initial _ _) touched
  have enough := result.enough_regular_at_exhaustion hε initialΦ fill feasible exhausted barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind) large
  have marks : (liveClasses ε result.final).marked.card = tagCount result.final.tag .empty := by
    rw [liveClasses_marked_card, fillUpClasses_marked_count, min_eq_left enough]
  have sources := fill.source_count_after_stageOne (by simp [three])
  have coverage := result.liveUsableMarked_coverage hε barrier kind unmarked
  rw [marks] at coverage
  omega

theorem Result.fillUp_early_bin_weight {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (early : fill.final.prepared.state.base.table.stage ≠ .four)
    (lowBeta : (fillUpClasses ε result.final).betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε result.final).lowKinds) :
    4 / 3 * (fill.final.prepared.state.largeSourceCount : ℝ) +
      2 * (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      2 * (fill.final.prepared.state.layout.methods.hard .largeMinus).state.schedule.outside +
      4 * ((fill.final.prepared.state.layout.methods.ff .quarterMinus).state.opened / 4 : ℕ) +
      3 * tagCount result.final.tag .empty ≤ (m : ℝ) - count result.final.tag Tag.heavyComplete + 47 / 3 ∧
    4 / 3 * (fill.final.prepared.state.largeSourceCount : ℝ) +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      3 * (fill.final.prepared.state.layout.methods.hard .largeMinus).state.schedule.outside +
      4 * tagCount result.final.tag .empty ≤ (m : ℝ) - count result.final.tag Tag.heavyComplete + 44 / 3 := by
  have separate : Disjoint (liveClasses ε result.final).lowKinds (liveClasses ε result.final).empty := by
    apply Finset.disjoint_left.mpr
    intro b low empty
    exact liveLowKinds_not_empty _ _ _ low empty
  have empty := fill.early_empty_group_count exhausted lowBeta barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind) separate early
  rw [result.liveClasses_empty_card, fillUpClasses_empty_count] at empty
  have emptyReal : (tagCount result.final.tag .empty : ℝ) ≤
      (fill.final.prepared.state.layout.methods.hard .largePlusBefore).state.schedule.outside +
      (fill.final.prepared.state.layout.methods.hard .largePlusAfter).state.schedule.outside + 2 := by exact_mod_cast empty
  have ratios := fill.early_largePlus_ratios lowBeta
  have lower := fill.final.prepared.state.layout.methods.early_group_bounds ratios.1 ratios.2
  simp only [Nat.cast_add] at lower
  have bins := result.fillUp_group_bin_inequality hε initialΦ fill
  have weight := result.fillUp_group_weight_inequality hε initialΦ fill feasible
  constructor <;> linarith [lower.1, lower.2]

end BinStretching.Starting
