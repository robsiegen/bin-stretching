module

public import BinStretching.StartingWeightBasedResolution
public import BinStretching.StartingFillUpDriver
public import BinStretching.StartingFillUpConservation

/-! # The starting phase and fill-up are composed up to genuine exhaustion

The theorem reduces completion to an exhaustion configuration of the
fill-up run started by the starting checkpoint. It certifies initialization,
physical realization and preservation of frozen bins.
-/

@[expose] public section

namespace BinStretching.Starting

/-- Unlike `prefixResult`, this adapter retains the unconsumed input. -/
def Checkpoint.transitionResult {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (trigger : Trigger ε checkpoint.final) : Result m ε input where
  consumed := checkpoint.consumed
  remaining := checkpoint.remaining
  final := checkpoint.final
  inputSplit := checkpoint.inputSplit
  trace := checkpoint.trace.trace
  history := checkpoint.history
  terminal := Or.inr (Or.inl trigger)

noncomputable def Checkpoint.FillUpExhaustion {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input) : Prop :=
  ∃ trigger : Trigger ε checkpoint.final,
    let fillUp := (checkpoint.transitionResult trigger).toFillUp hε feasible trigger
    fillUp.remaining ≠ [] ∧ FillUpPolicy.Exhausted (liveClasses ε checkpoint.final) fillUp.final.prepared.state

theorem Checkpoint.resolve_fillUp {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (positive : 0 < m) : checkpoint.FrozenSafeCompletion ∨ checkpoint.FillUpExhaustion hε feasible := by
  rcases checkpoint.resolve_weightBased hε feasible positive with finished | trigger
  · exact Or.inl finished
  · let handoff := (checkpoint.transitionResult trigger).handoff hε feasible trigger
    by_cases finished : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).remaining = []
    · left
      have certificate := handoff.complete_if_finished finished
      exact ⟨handoff.physical, certificate.1, certificate.2.1,
        certificate.2.2.1, certificate.2.2.2, handoff.frozen⟩
    · right
      exact ⟨trigger, finished, ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).exhausted_if_unpacked finished⟩

theorem starting_two_phase_resolution {m : ℕ} {ε : ℝ} (hε : Admissible ε) (large : 16000 ≤ m)
    (input : List ℝ) (feasible : ListFeasible m input) :
    let checkpoint := startingUntilGood hε large input feasible
    checkpoint.FrozenSafeCompletion ∨ checkpoint.FillUpExhaustion hε feasible :=
  (startingUntilGood hε large input feasible).resolve_fillUp hε feasible (by omega)

end BinStretching.Starting
