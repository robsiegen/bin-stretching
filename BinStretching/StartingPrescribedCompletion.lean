module

public import BinStretching.StartingAsymptoticPhysical
public import BinStretching.StartingUniformExhaustion

/-! # Completion retains the particular starting and fill-up physical execution

The continuation starts from an arbitrary physical realization of the actual
fill-up result. Thus no prior insertion or bin assignment is discarded.
-/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.toFillUp_lowWitness_finishes {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final) (range : CompletionRange ε m)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds) :
    ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).remaining = [] := by
  by_contra unfinished
  exact checkpoint.anyFillUp_lowWitness_no_exhaustion hε trigger _ _
    (by simpa only [Checkpoint.transitionResult, ← checkpoint.inputSplit] using feasible) range
    (((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).exhausted_if_unpacked unfinished)
    barrier witness kind


theorem Checkpoint.toFillUp_noLow_if_unpacked {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final) (range : CompletionRange ε m)
    (unfinished : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).remaining ≠ []) :
    outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool ∩
      (liveClasses ε checkpoint.final).lowKinds = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro barrier member
  exact unfinished (checkpoint.toFillUp_lowWitness_finishes hε feasible trigger range barrier
    (Finset.mem_inter.mp member).1 (Finset.mem_inter.mp member).2)

theorem Checkpoint.handoff_continuation {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final) (range : CompletionRange ε m)
    (handoff : FillUpHandoff (checkpoint.transitionResult trigger) hε feasible trigger) :
    ∃ final : Fin m → List ℝ,
      PackingRun (fun _ => 18 - 2 * ε) handoff.physical
        ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).remaining final ∧
      (∀ b, checkpoint.final.tag b = .frozen → final b = handoff.physical b) := by
  by_cases finished : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).remaining = []
  · refine ⟨handoff.physical, ?_, fun _ _ => rfl⟩
    rw [finished]
    exact .nil _
  · have noLow := checkpoint.toFillUp_noLow_if_unpacked hε feasible trigger range finished
    have exhausted := ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).exhausted_if_unpacked finished
    have saturated := (checkpoint.transitionResult trigger).noLow_top_saturation hε _ _ exhausted noLow
    exact handoff.weight_saturated_continuation (by have := range.1; omega) saturated


end BinStretching.Starting
