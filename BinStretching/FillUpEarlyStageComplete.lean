module

public import BinStretching.FillUpStageTwoWeight
public import BinStretching.StartingBetaGeometry
public import BinStretching.FiniteStageTwoExhaustion
public import BinStretching.FiniteStageTwoGeneral
public import BinStretching.StartingCheckpointResidual
public import BinStretching.StartingTwoPhase

/-! # Early-stage exhaustion bounds and their particular-driver corollaries -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.empty_count_positive {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (large : 16000 ≤ m)
    (low : 0 < count checkpoint.final.tag Tag.lowStart) : 0 < tagCount checkpoint.final.tag .empty := by
  have empty := checkpoint.empty_positive_fraction hε large low
  have size : (16000 : ℝ) ≤ m := by exact_mod_cast large
  have positive : (0 : ℝ) < tagCount checkpoint.final.tag .empty := by linarith
  exact_mod_cast positive

theorem Checkpoint.beforeThree_no_exhaustion {m : ℕ} {input future : List ℝ}
    (checkpoint : Checkpoint m (1 / 33 : ℝ) input) (hε : Admissible (1 / 33 : ℝ))
    (trigger : Trigger (1 / 33 : ℝ) checkpoint.final) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial (1 / 33 : ℝ) checkpoint.final)
      ((checkpoint.transitionResult trigger).liveCredit hε) initialΦ (1 / 33 : ℝ)
      (liveUnused (1 / 33 : ℝ) checkpoint.final) (liveClasses (1 / 33 : ℝ) checkpoint.final) future
      (checkpoint.transitionResult trigger).liveOrder)
    (feasible : ListFeasible m (checkpoint.consumed ++ future))
    (exhausted : Exhausted (liveClasses (1 / 33 : ℝ) checkpoint.final) fill.final.prepared.state)
    (early : stageRank fill.final.prepared.state.base.table.stage ≤ 1)
    (barrier : Fin (liveBins (1 / 33 : ℝ) checkpoint.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses (1 / 33 : ℝ) checkpoint.final).lowKinds)
    (large : 1000000 ≤ m - count checkpoint.final.tag Tag.heavyComplete) : False := by
  let result := checkpoint.transitionResult trigger
  have weight := result.fillUp_beforeThree_empty_weight hε initialΦ fill feasible exhausted early barrier witness kind
  have enough := result.enough_regular_at_exhaustion hε initialΦ fill feasible exhausted barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind)
    (by change 91 ≤ m - count checkpoint.final.tag Tag.heavyComplete; omega)
  have low := count_positive checkpoint.final.tag Tag.lowStart (liveAddress (1 / 33 : ℝ) checkpoint.final barrier)
    ((mem_liveClasses_lowKinds _ _ _).mp kind)
  have positive := checkpoint.empty_count_positive hε (by omega) low
  have mass : (1000000 : ℝ) ≤ (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by
    have nat : 1000000 + count checkpoint.final.tag Tag.heavyComplete ≤ m := by omega
    have real : (1000000 : ℝ) + count checkpoint.final.tag Tag.heavyComplete ≤ m := by exact_mod_cast nat
    linarith
  exact stageTwo_one_over_33_size_bound _ _ _ mass (checkpoint.empty_count_budget hε low) weight
    (fun betaLower => checkpoint.beta_geometry hε low positive enough betaLower)

theorem Checkpoint.beforeThree_no_exhaustion_general {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (trigger : Trigger ε checkpoint.final) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε checkpoint.final)
      ((checkpoint.transitionResult trigger).liveCredit hε) initialΦ ε
      (liveUnused ε checkpoint.final) (liveClasses ε checkpoint.final) future
      (checkpoint.transitionResult trigger).liveOrder)
    (feasible : ListFeasible m (checkpoint.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε checkpoint.final) fill.final.prepared.state)
    (early : stageRank fill.final.prepared.state.base.table.stage ≤ 1)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 1000000 ≤ m - count checkpoint.final.tag Tag.heavyComplete)
    (strict : 0 < 2 - 60 * ε - 6 * ε ^ 2)
    (margin : 10000000 ≤ (2 - 60 * ε - 6 * ε ^ 2) *
      ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete)) : False := by
  let result := checkpoint.transitionResult trigger
  have weight := result.fillUp_beforeThree_empty_weight hε initialΦ fill feasible exhausted early barrier witness kind
  have enough := result.enough_regular_at_exhaustion hε initialΦ fill feasible exhausted barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind)
    (by change 91 ≤ m - count checkpoint.final.tag Tag.heavyComplete; omega)
  have low := count_positive checkpoint.final.tag Tag.lowStart (liveAddress ε checkpoint.final barrier)
    ((mem_liveClasses_lowKinds _ _ _).mp kind)
  have positive := checkpoint.empty_count_positive hε (by omega) low
  have mass : (1000000 : ℝ) ≤ (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by
    have nat : 1000000 + count checkpoint.final.tag Tag.heavyComplete ≤ m := by omega
    have real : (1000000 : ℝ) + count checkpoint.final.tag Tag.heavyComplete ≤ m := by exact_mod_cast nat
    linarith
  exact stageTwo_general_size_bound hε strict _ _ _ (by linarith) margin (checkpoint.empty_count_budget hε low) weight
    (fun betaLower => checkpoint.beta_geometry hε low positive enough betaLower)


theorem Checkpoint.toFillUp_finishes_beforeThree {m : ℕ} {input : List ℝ}
    (checkpoint : Checkpoint m (1 / 33 : ℝ) input) (hε : Admissible (1 / 33 : ℝ))
    (feasible : ListFeasible m input) (trigger : Trigger (1 / 33 : ℝ) checkpoint.final)
    (early : stageRank ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage ≤ 1)
    (barrier : Fin (liveBins (1 / 33 : ℝ) checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses (1 / 33 : ℝ) checkpoint.final).lowKinds)
    (large : 1000000 ≤ m - count checkpoint.final.tag Tag.heavyComplete) :
    ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).remaining = [] := by
  by_contra unfinished
  exact checkpoint.beforeThree_no_exhaustion hε trigger _ _
    (by simpa only [Checkpoint.transitionResult, ← checkpoint.inputSplit] using feasible)
    (((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).exhausted_if_unpacked unfinished)
    early barrier witness kind large

theorem Checkpoint.beforeThree_completion {m : ℕ} {input : List ℝ}
    (checkpoint : Checkpoint m (1 / 33 : ℝ) input) (hε : Admissible (1 / 33 : ℝ))
    (feasible : ListFeasible m input) (trigger : Trigger (1 / 33 : ℝ) checkpoint.final)
    (early : stageRank ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage ≤ 1)
    (barrier : Fin (liveBins (1 / 33 : ℝ) checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses (1 / 33 : ℝ) checkpoint.final).lowKinds)
    (large : 1000000 ≤ m - count checkpoint.final.tag Tag.heavyComplete) : checkpoint.FrozenSafeCompletion := by
  have finished := checkpoint.toFillUp_finishes_beforeThree hε feasible trigger early barrier witness kind large
  let handoff := (checkpoint.transitionResult trigger).handoff hε feasible trigger
  have certificate := handoff.complete_if_finished finished
  exact ⟨handoff.physical, certificate.1, certificate.2.1, certificate.2.2.1,
    certificate.2.2.2, handoff.frozen⟩

theorem Checkpoint.beforeThree_completion_large {m : ℕ} {input : List ℝ}
    (checkpoint : Checkpoint m (1 / 33 : ℝ) input) (hε : Admissible (1 / 33 : ℝ))
    (feasible : ListFeasible m input) (trigger : Trigger (1 / 33 : ℝ) checkpoint.final)
    (early : stageRank ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage ≤ 1)
    (barrier : Fin (liveBins (1 / 33 : ℝ) checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses (1 / 33 : ℝ) checkpoint.final).lowKinds)
    (large : 64000064 ≤ m) : checkpoint.FrozenSafeCompletion := by
  have low := count_positive checkpoint.final.tag Tag.lowStart (liveAddress (1 / 33 : ℝ) checkpoint.final barrier)
    ((mem_liveClasses_lowKinds _ _ _).mp kind)
  have mass := checkpoint.residual_positive_fraction hε (by omega) low
  have bins : (64000064 : ℝ) ≤ m := by exact_mod_cast large
  have residual : 1000000 ≤ m - count checkpoint.final.tag Tag.heavyComplete := by
    have bound : (1000000 : ℝ) ≤ (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by linarith
    have heavy : count checkpoint.final.tag Tag.heavyComplete ≤ m := count_le_bins _ _
    rw [← Nat.cast_sub heavy] at bound
    exact_mod_cast bound
  exact checkpoint.beforeThree_completion hε feasible trigger early barrier witness kind residual

end BinStretching.Starting
