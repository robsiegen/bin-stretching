module

public import BinStretching.FillUpStageFourTargets
public import BinStretching.FillUpJointPotential
public import BinStretching.FillUpFundingRemainder

/-! # The low-beta Stage-4 potential of an actual fill-up execution

All counting terms are obtained from the execution. The only geometric
witness is one still-unused low-class bin outside the special set.
-/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Result.fillUp_stageFour_low_potential {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (four : fill.final.prepared.state.base.table.stage = .four)
    (lowBeta : (fillUpClasses ε result.final).betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε result.final).lowKinds) :
    20 * ((lowLevelBins ε result.final).card : ℝ) + 36 * tagCount result.final.tag .empty ≤
      15 * ((m : ℝ) - count result.final.tag Tag.heavyComplete) + 611 := by
  obtain ⟨beyond, touched⟩ := result.fillUp_stageFour_low_targets hε initialΦ fill four lowBeta barrier witness kind
  have joint := result.fillUp_joint_potential hε initialΦ fill feasible exhausted barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind)
    (liveUsableLow ε result.final) (liveUsableLow_disjoint_empty _ _) beyond
    (liveUsableLow_initial _ _) touched
  have sources := fill.source_count_after_stageOne (by simp [four])
  have low := result.liveUsableLow_coverage hε
  have cover : (lowLevelBins ε result.final).card ≤ fill.final.prepared.state.largeSourceCount +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      (liveUsableLow ε result.final).card + 17 := by omega
  have coverReal : ((lowLevelBins ε result.final).card : ℝ) ≤
      (fill.final.prepared.state.largeSourceCount : ℝ) +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      (liveUsableLow ε result.final).card + 17 := by exact_mod_cast cover
  rw [result.liveClasses_empty_card, fillUpClasses_empty_count] at joint
  linarith

end BinStretching.Starting
