module

public import BinStretching.StartingWeightBasedCompletion

/-! # Resolution of the starting checkpoint by completion or counted-volume handoff -/

@[expose] public section

namespace BinStretching.Starting

theorem Checkpoint.resolve_weightBased {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (positive : 0 < m) : checkpoint.FrozenSafeCompletion ∨ Trigger ε checkpoint.final := by
  rcases checkpoint.resolve_frozen hε feasible positive with finished | trigger | weightBased
  · exact Or.inl finished
  · exact Or.inr trigger
  · left
    have future : ListFeasible m (checkpoint.prefixResult.consumed ++ checkpoint.remaining) := by
      simpa only [Checkpoint.prefixResult, ← checkpoint.inputSplit] using feasible
    obtain ⟨final, run, _, _, _, frozen⟩ := checkpoint.prefixResult.weightBased_future_frozen hε positive future weightBased
    exact checkpoint.complete_from_frozen_continuation hε final run frozen


end BinStretching.Starting
