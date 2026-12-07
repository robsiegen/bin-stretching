module

public import BinStretching.StartingStageFourResolution
public import BinStretching.FillUpStageThreeComplete
public import BinStretching.FillUpStageThreeHighComplete

/-! # The starting-to-fill-up theorem excludes both late stages with a surviving low bin -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.stageThree_completion_large {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final)
    (three : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage = .three)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 17417280 ≤ m) : checkpoint.FrozenSafeCompletion := by
  by_cases lowBeta : (fillUpClasses ε checkpoint.final).betaInitial ≤ (9 - ε) / 2
  · exact checkpoint.stageThreeA_completion_large hε feasible trigger three lowBeta barrier witness kind (by omega)
  · exact checkpoint.stageThreeB_completion_large hε feasible trigger three (lt_of_not_ge lowBeta) barrier witness kind large

noncomputable def Checkpoint.EarlyOrNoLowExhaustion {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input) : Prop :=
  ∃ trigger : Trigger ε checkpoint.final,
    let fill := (checkpoint.transitionResult trigger).toFillUp hε feasible trigger
    fill.remaining ≠ [] ∧ Exhausted (liveClasses ε checkpoint.final) fill.final.prepared.state ∧
      ((fill.final.prepared.state.base.table.stage = .one ∨ fill.final.prepared.state.base.table.stage = .two) ∨
        outside fill.final.prepared.state.base.physical.pool ∩ (liveClasses ε checkpoint.final).lowKinds = ∅)

theorem Checkpoint.resolve_lateStages {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (large : 50988864 ≤ m) :
    checkpoint.FrozenSafeCompletion ∨ checkpoint.EarlyOrNoLowExhaustion hε feasible := by
  rcases checkpoint.resolve_fillUp hε feasible (by omega) with finished | exhaustion
  · exact Or.inl finished
  obtain ⟨trigger, unfinished, exhausted⟩ := exhaustion
  by_cases available : (outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool ∩
        (liveClasses ε checkpoint.final).lowKinds).Nonempty
  · obtain ⟨barrier, member⟩ := available
    obtain ⟨witness, kind⟩ := Finset.mem_inter.mp member
    cases stage : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage
    · exact Or.inr ⟨trigger, unfinished, exhausted, Or.inl (Or.inl stage)⟩
    · exact Or.inr ⟨trigger, unfinished, exhausted, Or.inl (Or.inr stage)⟩
    · exact Or.inl (checkpoint.stageThree_completion_large hε feasible trigger stage barrier witness kind (by omega))
    · exact Or.inl (checkpoint.stageFour_completion_large hε feasible trigger stage barrier witness kind large)
  · exact Or.inr ⟨trigger, unfinished, exhausted, Or.inr (Finset.not_nonempty_iff_eq_empty.mp available)⟩


end BinStretching.Starting
