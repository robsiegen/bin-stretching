module

public import BinStretching.StartingWitnessResolution
public import BinStretching.StartingPairTopSaturation
public import BinStretching.StartingFillUpWeightContinuation

/-! # Complete physical executions for the explicit large-bin range

At epsilon one over thirty-three, every feasible finite input has a completed
physical trace extending the prescribed starting and fill-up phases (or their
proved good-situation continuations). The threshold is sufficient, not optimal.
This statement does not by itself package a uniform causal online strategy.
-/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.noLow_completion {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (feasible : ListFeasible m input) (positive : 0 < m)
    (exhaustion : checkpoint.NoLowFillUpExhaustion hε feasible) : checkpoint.FrozenSafeCompletion := by
  obtain ⟨trigger, _, exhausted, noLow⟩ := exhaustion
  let result := checkpoint.transitionResult trigger
  have saturated := result.noLow_top_saturation hε _ (result.toFillUp hε feasible trigger) exhausted noLow
  exact (result.handoff hε feasible trigger).weight_saturated_completion positive saturated

theorem Checkpoint.complete_large {m : ℕ} {input : List ℝ}
    (checkpoint : Checkpoint m (1 / 33 : ℝ) input) (hε : Admissible (1 / 33 : ℝ))
    (feasible : ListFeasible m input) (large : 64000064 ≤ m) : checkpoint.FrozenSafeCompletion := by
  rcases checkpoint.resolve_lowWitness hε feasible large with finished | exhaustion
  · exact finished
  · exact checkpoint.noLow_completion hε feasible (by omega) exhaustion

theorem starting_complete_large {m : ℕ} (large : 64000064 ≤ m)
    (input : List ℝ) (feasible : ListFeasible m input) :
    let hε := epsilon_one_over_33_strict.1
    let checkpoint := startingUntilGood hε (by omega) input feasible
    checkpoint.FrozenSafeCompletion :=
  (startingUntilGood epsilon_one_over_33_strict.1 (by omega) input feasible).complete_large
    epsilon_one_over_33_strict.1 feasible large

theorem complete_physical_packing_large {m : ℕ} (large : 64000064 ≤ m)
    (input : List ℝ) (feasible : ListFeasible m input) : CompletePhysicalPacking m (1 / 33 : ℝ) input :=
  (starting_complete_large large input feasible).complete

end BinStretching.Starting
