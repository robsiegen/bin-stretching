module

public import BinStretching.StartingEpsilonCompletion
public import BinStretching.StartingCompletionRange

/-! # Eventually complete physical traces throughout the manuscript's open epsilon interval

The quantified threshold depends only on epsilon. The conclusion concerns
complete physical insertion traces, not a packaged causal online strategy.
-/

@[expose] public section

namespace BinStretching.Starting

theorem starting_complete_eventually {ε : ℝ} (hε : Admissible ε)
    (strict : 0 < 2 - 60 * ε - 6 * ε ^ 2) :
    ∃ N : ℕ, ∀ (m : ℕ) (_large : N ≤ m) (input : List ℝ) (feasible : ListFeasible m input),
      ∃ (enough : 16000 ≤ m), (startingUntilGood hε enough input feasible).FrozenSafeCompletion := by
  obtain ⟨N, bound⟩ := exists_completion_threshold strict
  refine ⟨N, ?_⟩
  intro m large input feasible
  obtain ⟨bins, margin⟩ := bound m large
  have enough : 16000 ≤ m := by omega
  exact ⟨enough, (startingUntilGood hε enough input feasible).complete_large_margin hε feasible bins strict margin⟩

theorem complete_physical_packing_eventually {ε : ℝ} (hε : Admissible ε)
    (strict : 0 < 2 - 60 * ε - 6 * ε ^ 2) :
    ∃ N : ℕ, ∀ (m : ℕ), N ≤ m → ∀ (input : List ℝ), ListFeasible m input →
      CompletePhysicalPacking m ε input := by
  obtain ⟨N, complete⟩ := starting_complete_eventually hε strict
  refine ⟨N, ?_⟩
  intro m large input feasible
  obtain ⟨_, finished⟩ := complete m large input feasible
  exact finished.complete

theorem manuscript_interval_physical_completion {ε : ℝ}
    (lower : (1 : ℝ) / 33 ≤ ε) (upper : ε < 2 * Real.sqrt (19 / 3 : ℝ) - 5) :
    ∃ N : ℕ, ∀ (m : ℕ), N ≤ m → ∀ (input : List ℝ), ListFeasible m input →
      CompletePhysicalPacking m ε input := by
  obtain ⟨hε, strict⟩ := exhaustion_interval_conditions lower upper
  exact complete_physical_packing_eventually hε strict

end BinStretching.Starting
