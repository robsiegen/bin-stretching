module

public import BinStretching.FillUpHighBetaCounts
public import BinStretching.FillUpStageThreeHighTargets
public import BinStretching.FillUpFundingRemainder

/-! # The finite Stage-3B potential is obtained from the concrete execution -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Result.fillUp_stageThreeB_coverage {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (three : fill.final.prepared.state.base.table.stage = .three)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε result.final).betaInitial)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε result.final).lowKinds) :
    (lowLevelBins ε result.final).card ≤ fill.final.prepared.state.largeSourceCount +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      (fill.final.prepared.state.layout.methods.hard .largeMinus).state.schedule.outside +
      (fill.final.prepared.state.layout.methods.ff .quarterMinus).state.opened / 4 + 18 := by
  obtain ⟨beyond, touched⟩ := result.fillUp_stageThreeB_low_targets hε initialΦ fill three highBeta barrier witness kind
  have groups := fill.low_group_count barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind)
    (liveUsableLow ε result.final) beyond (liveUsableLow_disjoint_empty _ _)
    (liveUsableLow_initial _ _) touched
  have sources := fill.source_count_after_stageOne (by simp [three])
  have coverage := result.liveUsableLow_coverage hε
  omega

theorem Result.fillUp_stageThreeB_potential {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (three : fill.final.prepared.state.base.table.stage = .three)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε result.final).betaInitial)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε result.final).lowKinds) :
    8 * (fillUpClasses ε result.final).betaInitial * (lowLevelBins ε result.final).card +
      10 * (9 - ε) * tagCount result.final.tag .empty ≤
      6 * (fillUpClasses ε result.final).betaInitial * ((m : ℝ) - count result.final.tag Tag.heavyComplete) + 1428 := by
  have separate : Disjoint (liveClasses ε result.final).lowKinds (liveClasses ε result.final).empty := by
    apply Finset.disjoint_left.mpr
    intro b low empty
    exact liveLowKinds_not_empty _ _ _ low empty
  have empty := fill.low_empty_group_count exhausted barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind) separate (by simp [three])
  rw [result.liveClasses_empty_card, fillUpClasses_empty_count] at empty
  have emptyReal : (tagCount result.final.tag .empty : ℝ) ≤
      (fill.final.prepared.state.layout.methods.hard .quarterPlus).state.schedule.outside +
      (fill.final.prepared.state.layout.methods.hard .largePlusBefore).state.schedule.outside +
      (fill.final.prepared.state.layout.methods.hard .largePlusAfter).state.schedule.outside + 3 := by exact_mod_cast empty
  have coverage := result.fillUp_stageThreeB_coverage hε initialΦ fill three highBeta barrier witness kind
  have coverageReal : ((lowLevelBins ε result.final).card : ℝ) ≤
      (fill.final.prepared.state.largeSourceCount : ℝ) +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      (fill.final.prepared.state.layout.methods.hard .largeMinus).state.schedule.outside +
      ((fill.final.prepared.state.layout.methods.ff .quarterMinus).state.opened / 4 : ℕ) + 18 := by exact_mod_cast coverage
  have cap := fillUpClasses_beta_bound result.final hε
  have betaPositive : 0 ≤ (fillUpClasses ε result.final).betaInitial := by linarith [hε.2]
  have onlinePositive : 0 ≤ 18 - 2 * ε := by linarith [hε.2]
  have weightPositive : 0 ≤ 6 * (fillUpClasses ε result.final).betaInitial - (18 - 2 * ε) := by linarith [hε.2]
  have ratios := fill.highBeta_largePlus_ratios highBeta
  have groups := fill.final.prepared.state.layout.methods.highBeta_group_bound hε highBeta.le cap ratios.1 ratios.2
  simp only [Nat.cast_add] at groups
  have bins := mul_le_mul_of_nonneg_left (result.fillUp_group_bin_inequality hε initialΦ fill) onlinePositive
  have weight := mul_le_mul_of_nonneg_left (result.fillUp_group_weight_inequality hε initialΦ fill feasible) weightPositive
  have coverPaid := mul_le_mul_of_nonneg_left coverageReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) betaPositive)
  have emptyPaid := mul_le_mul_of_nonneg_left emptyReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) onlinePositive)
  have quarterPaid := mul_nonneg
    (show 0 ≤ (18 - 2 * ε) - 2 * (fillUpClasses ε result.final).betaInitial by linarith [hε.1])
    (Nat.cast_nonneg (α := ℝ) (fill.final.prepared.state.layout.methods.ff .quarter).state.opened)
  nlinarith only [bins, weight, groups, coverPaid, emptyPaid, quarterPaid, cap, hε.1]

end BinStretching.Starting
