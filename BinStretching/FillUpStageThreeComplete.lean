module

public import BinStretching.FillUpStageThreeBudgets
public import BinStretching.FiniteExhaustion
public import BinStretching.StartingCheckpointResidual

/-! # The actual Stage-3A endpoint completes for sufficiently many residual bins -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.stageThreeA_execution_size_bound {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (trigger : Trigger ε checkpoint.final) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε checkpoint.final)
      ((checkpoint.transitionResult trigger).liveCredit hε) initialΦ ε
      (liveUnused ε checkpoint.final) (liveClasses ε checkpoint.final) future
      (checkpoint.transitionResult trigger).liveOrder)
    (feasible : ListFeasible m (checkpoint.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε checkpoint.final) fill.final.prepared.state)
    (three : fill.final.prepared.state.base.table.stage = .three)
    (lowBeta : (fillUpClasses ε checkpoint.final).betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 91 ≤ m - count checkpoint.final.tag Tag.heavyComplete) :
    (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete ≤ 17967 := by
  let result := checkpoint.transitionResult trigger
  have coverage := result.fillUp_stageThreeA_coverage hε initialΦ fill feasible exhausted
    three lowBeta barrier witness kind large
  have coverageReal : (tagCount checkpoint.final.tag .empty : ℝ) ≤
      (fill.final.prepared.state.largeSourceCount : ℝ) +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      (fill.final.prepared.state.layout.methods.hard .largeMinus).state.schedule.outside +
      ((fill.final.prepared.state.layout.methods.ff .quarterMinus).state.opened / 4 : ℕ) + 18 := by
    exact_mod_cast coverage
  have budgets := result.fillUp_early_bin_weight hε initialΦ fill feasible exhausted (by simp [three])
    lowBeta barrier witness kind
  have low := count_positive checkpoint.final.tag Tag.lowStart (liveAddress ε checkpoint.final barrier)
    ((mem_liveClasses_lowKinds _ _ _).mp kind)
  have mass : (0 : ℝ) ≤ (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by
    have bound : (count checkpoint.final.tag Tag.heavyComplete : ℝ) ≤ m := by
      exact_mod_cast count_le_bins checkpoint.final.tag Tag.heavyComplete
    linarith
  have finite := stageThreeA_finite_size_bound hε
    ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete) (tagCount checkpoint.final.tag .empty)
    fill.final.prepared.state.largeSourceCount (fill.final.prepared.state.layout.methods.ff .quarter).state.opened
    (fill.final.prepared.state.layout.methods.hard .largeMinus).state.schedule.outside
    ((fill.final.prepared.state.layout.methods.ff .quarterMinus).state.opened / 4 : ℕ)
    (47 / 3) (44 / 3) 18 mass (Nat.cast_nonneg _) (by norm_num) (by norm_num) (by norm_num)
    (checkpoint.empty_count_budget hε low) coverageReal budgets.1 budgets.2
  linarith

theorem Checkpoint.toFillUp_finishes_stageThreeA {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final)
    (three : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage = .three)
    (lowBeta : (fillUpClasses ε checkpoint.final).betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 17967 < m - count checkpoint.final.tag Tag.heavyComplete) :
    ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).remaining = [] := by
  by_contra unfinished
  have bound := checkpoint.stageThreeA_execution_size_bound hε trigger _ _
    (by simpa only [Checkpoint.transitionResult, ← checkpoint.inputSplit] using feasible)
    (((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).exhausted_if_unpacked unfinished)
    three lowBeta barrier witness kind (by omega)
  have heavy := count_le_bins checkpoint.final.tag Tag.heavyComplete
  have largeReal : (17967 : ℝ) < (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by
    have nat : 17967 + count checkpoint.final.tag Tag.heavyComplete < m := by omega
    have real : (17967 : ℝ) + count checkpoint.final.tag Tag.heavyComplete < m := by exact_mod_cast nat
    linarith
  linarith

theorem Checkpoint.stageThreeA_completion {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final)
    (three : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage = .three)
    (lowBeta : (fillUpClasses ε checkpoint.final).betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 17967 < m - count checkpoint.final.tag Tag.heavyComplete) : checkpoint.FrozenSafeCompletion := by
  have finished := checkpoint.toFillUp_finishes_stageThreeA hε feasible trigger three lowBeta barrier witness kind large
  let handoff := (checkpoint.transitionResult trigger).handoff hε feasible trigger
  have certificate := handoff.complete_if_finished finished
  exact ⟨handoff.physical, certificate.1, certificate.2.1, certificate.2.2.1,
    certificate.2.2.2, handoff.frozen⟩

theorem Checkpoint.stageThreeA_completion_large {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final)
    (three : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage = .three)
    (lowBeta : (fillUpClasses ε checkpoint.final).betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 1149952 ≤ m) : checkpoint.FrozenSafeCompletion := by
  have low := count_positive checkpoint.final.tag Tag.lowStart (liveAddress ε checkpoint.final barrier)
    ((mem_liveClasses_lowKinds _ _ _).mp kind)
  have mass := checkpoint.residual_positive_fraction hε (by omega) low
  have bins : (1149952 : ℝ) ≤ m := by exact_mod_cast large
  have residual : 17967 < m - count checkpoint.final.tag Tag.heavyComplete := by
    have bound : (17967 : ℝ) < (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by linarith
    have heavy : count checkpoint.final.tag Tag.heavyComplete ≤ m := count_le_bins _ _
    rw [← Nat.cast_sub heavy] at bound
    exact_mod_cast bound
  exact checkpoint.stageThreeA_completion hε feasible trigger three lowBeta barrier witness kind residual

end BinStretching.Starting
