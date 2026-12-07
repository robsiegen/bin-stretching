module

public import BinStretching.StartingLateStageResolution
public import BinStretching.FillUpEarlyStageComplete

/-! # At epsilon one over thirty-three, every stage is excluded when a low witness remains -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.lowWitness_completion_large {m : ℕ} {input : List ℝ}
    (checkpoint : Checkpoint m (1 / 33 : ℝ) input) (hε : Admissible (1 / 33 : ℝ))
    (feasible : ListFeasible m input) (trigger : Trigger (1 / 33 : ℝ) checkpoint.final)
    (barrier : Fin (liveBins (1 / 33 : ℝ) checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses (1 / 33 : ℝ) checkpoint.final).lowKinds)
    (large : 64000064 ≤ m) : checkpoint.FrozenSafeCompletion := by
  cases stage : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage
  · exact checkpoint.beforeThree_completion_large hε feasible trigger (by simp [stage, stageRank]) barrier witness kind large
  · exact checkpoint.beforeThree_completion_large hε feasible trigger (by simp [stage, stageRank]) barrier witness kind large
  · exact checkpoint.stageThree_completion_large hε feasible trigger stage barrier witness kind (by omega)
  · exact checkpoint.stageFour_completion_large hε feasible trigger stage barrier witness kind (by omega)

noncomputable def Checkpoint.NoLowFillUpExhaustion {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input) : Prop :=
  ∃ trigger : Trigger ε checkpoint.final,
    let fill := (checkpoint.transitionResult trigger).toFillUp hε feasible trigger
    fill.remaining ≠ [] ∧ Exhausted (liveClasses ε checkpoint.final) fill.final.prepared.state ∧
      outside fill.final.prepared.state.base.physical.pool ∩ (liveClasses ε checkpoint.final).lowKinds = ∅

theorem Checkpoint.resolve_lowWitness {m : ℕ} {input : List ℝ}
    (checkpoint : Checkpoint m (1 / 33 : ℝ) input) (hε : Admissible (1 / 33 : ℝ))
    (feasible : ListFeasible m input) (large : 64000064 ≤ m) :
    checkpoint.FrozenSafeCompletion ∨ checkpoint.NoLowFillUpExhaustion hε feasible := by
  rcases checkpoint.resolve_fillUp hε feasible (by omega) with finished | exhaustion
  · exact Or.inl finished
  obtain ⟨trigger, unfinished, exhausted⟩ := exhaustion
  by_cases available : (outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool ∩
        (liveClasses (1 / 33 : ℝ) checkpoint.final).lowKinds).Nonempty
  · obtain ⟨barrier, member⟩ := available
    obtain ⟨witness, kind⟩ := Finset.mem_inter.mp member
    exact Or.inl (checkpoint.lowWitness_completion_large hε feasible trigger barrier witness kind large)
  · exact Or.inr ⟨trigger, unfinished, exhausted, Finset.not_nonempty_iff_eq_empty.mp available⟩


end BinStretching.Starting
