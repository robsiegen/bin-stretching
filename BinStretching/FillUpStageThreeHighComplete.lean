module

public import BinStretching.FillUpStageThreeHighBudgets
public import BinStretching.StartingHighBetaGeometry
public import BinStretching.FiniteHighBetaExhaustion
public import BinStretching.StartingCheckpointResidual

/-! # The actual Stage-3B endpoint completes for sufficiently many residual bins -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.stageThreeB_execution_size_bound {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (trigger : Trigger ε checkpoint.final) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε checkpoint.final)
      ((checkpoint.transitionResult trigger).liveCredit hε) initialΦ ε
      (liveUnused ε checkpoint.final) (liveClasses ε checkpoint.final) future
      (checkpoint.transitionResult trigger).liveOrder)
    (feasible : ListFeasible m (checkpoint.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε checkpoint.final) fill.final.prepared.state)
    (three : fill.final.prepared.state.base.table.stage = .three)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε checkpoint.final).betaInitial)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 91 ≤ m - count checkpoint.final.tag Tag.heavyComplete) :
    (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete ≤ 272144 := by
  let result := checkpoint.transitionResult trigger
  have potential := result.fillUp_stageThreeB_potential hε initialΦ fill feasible exhausted
    three highBeta barrier witness kind
  have enough := result.enough_regular_at_exhaustion hε initialΦ fill feasible exhausted barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind) large
  have low := count_positive checkpoint.final.tag Tag.lowStart (liveAddress ε checkpoint.final barrier)
    ((mem_liveClasses_lowKinds _ _ _).mp kind)
  have mass : (0 : ℝ) ≤ (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by
    have bound : (count checkpoint.final.tag Tag.heavyComplete : ℝ) ≤ m := by
      exact_mod_cast count_le_bins checkpoint.final.tag Tag.heavyComplete
    linarith
  exact stageThreeB_finite_size_bound hε highBeta.le (fillUpClasses_beta_bound checkpoint.final hε)
    ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete) (tagCount checkpoint.final.tag .empty)
    (lowLevelBins ε checkpoint.final).card mass (Nat.cast_nonneg _)
    (checkpoint.highBeta_geometry hε low highBeta enough) potential

theorem Checkpoint.toFillUp_finishes_stageThreeB {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final)
    (three : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage = .three)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε checkpoint.final).betaInitial)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 272144 < m - count checkpoint.final.tag Tag.heavyComplete) :
    ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).remaining = [] := by
  by_contra unfinished
  have bound := checkpoint.stageThreeB_execution_size_bound hε trigger _ _
    (by simpa only [Checkpoint.transitionResult, ← checkpoint.inputSplit] using feasible)
    (((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).exhausted_if_unpacked unfinished)
    three highBeta barrier witness kind (by omega)
  have heavy := count_le_bins checkpoint.final.tag Tag.heavyComplete
  have largeReal : (272144 : ℝ) < (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by
    have nat : 272144 + count checkpoint.final.tag Tag.heavyComplete < m := by omega
    have real : (272144 : ℝ) + count checkpoint.final.tag Tag.heavyComplete < m := by exact_mod_cast nat
    linarith
  linarith

theorem Checkpoint.stageThreeB_completion {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final)
    (three : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage = .three)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε checkpoint.final).betaInitial)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 272144 < m - count checkpoint.final.tag Tag.heavyComplete) : checkpoint.FrozenSafeCompletion := by
  have finished := checkpoint.toFillUp_finishes_stageThreeB hε feasible trigger three highBeta barrier witness kind large
  let handoff := (checkpoint.transitionResult trigger).handoff hε feasible trigger
  have certificate := handoff.complete_if_finished finished
  exact ⟨handoff.physical, certificate.1, certificate.2.1, certificate.2.2.1,
    certificate.2.2.2, handoff.frozen⟩

theorem Checkpoint.stageThreeB_completion_large {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final)
    (three : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage = .three)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε checkpoint.final).betaInitial)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 17417280 ≤ m) : checkpoint.FrozenSafeCompletion := by
  have low := count_positive checkpoint.final.tag Tag.lowStart (liveAddress ε checkpoint.final barrier)
    ((mem_liveClasses_lowKinds _ _ _).mp kind)
  have mass := checkpoint.residual_positive_fraction hε (by omega) low
  have bins : (17417280 : ℝ) ≤ m := by exact_mod_cast large
  have residual : 272144 < m - count checkpoint.final.tag Tag.heavyComplete := by
    have bound : (272144 : ℝ) < (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by linarith
    have heavy : count checkpoint.final.tag Tag.heavyComplete ≤ m := count_le_bins _ _
    rw [← Nat.cast_sub heavy] at bound
    exact_mod_cast bound
  exact checkpoint.stageThreeB_completion hε feasible trigger three highBeta barrier witness kind residual

end BinStretching.Starting
