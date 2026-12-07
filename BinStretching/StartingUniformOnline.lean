module

public import BinStretching.StartingFillUpOnline
public import BinStretching.StartingWeightBasedOnline
public import BinStretching.StartingCheckpointPrefix

/-! # A single causal strategy throughout the proved completion range

The strategy is chosen before its input. Starting checkpoints advance on
the observed prefix; every stopping branch has a causal continuation.
-/

@[expose] public section

namespace BinStretching.Starting

open OnlinePacking

theorem Checkpoint.good_canContinue {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (positive : 0 < m)
    (good : GoodState ε checkpoint.final) :
    CanContinue (18 - 2 * ε) checkpoint.consumed checkpoint.final.physical := by
  rcases good with simple | weightBased | saturated
  · exact checkpoint.prefixResult.firstFitGood_canContinue hε simple.firstFitGood
  · exact checkpoint.prefixResult.weightBased_canContinue hε positive weightBased
  · apply checkpoint.prefixResult.weight_canContinue hε positive (topWeight ε) (Or.inl rfl)
    rw [← checkpoint.prefixResult.virtual_weight]
    exact saturated.ge

/-- The global causal construction before normalization. At each
observed prefix it either continues the starting phase by one physical
insertion, switches at a good situation, or switches at the fill-up trigger.
Each switch starts from the exact current physical bins. `CompletionRange`
provides the bin-count and numerical hypotheses used by the completion
proofs; this theorem does not assume that a future packing already exists. -/
theorem starting_canContinue {m : ℕ} {ε : ℝ} (hε : Admissible ε) (range : CompletionRange ε m) :
    CanContinue (18 - 2 * ε) [] (fun _ : Fin m => []) := by
  have large : 16000 ≤ m := by have := range.1; omega
  have positive : 0 < m := by omega
  let base : Checkpoint m ε [] := {
    consumed := []
    remaining := []
    final := initial m
    inputSplit := rfl
    trace := .nil _
    history := initial_history hε m
    terminal := Or.inl rfl }
  let State := Σ input : List ℝ, Checkpoint m ε input
  let physical := fun state : State => state.2.final.physical
  let valid := fun observed (state : State) => state.1 = observed ∧ state.2.remaining = []
  change CanContinue (18 - 2 * ε) [] (physical ⟨[], base⟩)
  apply canContinue_of_progress physical (⟨[], base⟩ : State) valid ⟨rfl, rfl⟩
  intro observed state x certified feasible
  rcases state with ⟨input, checkpoint⟩
  rcases certified with ⟨rfl, finished⟩
  change checkpoint.remaining = [] at finished
  have consumed : checkpoint.consumed = input := by
    simpa only [finished, List.append_nil] using checkpoint.inputSplit.symm
  have fullFeasible : ListFeasible m (input ++ [x]) := by simpa only [List.nil_append] using feasible
  by_cases good : GoodState ε checkpoint.final
  · right
    simpa only [List.nil_append, ← consumed] using checkpoint.good_canContinue hε positive good
  by_cases trigger : Trigger ε checkpoint.final
  · right
    have earlier : ListFeasible m checkpoint.consumed := consumed.symm ▸ fullFeasible.prefix
    simpa only [List.nil_append, ← consumed] using checkpoint.fillUp_canContinue hε earlier trigger range
  left
  let extended := startingUntilGood hε large (input ++ [x]) fullFeasible
  obtain ⟨stopped, one⟩ :=
    checkpoint.one_item_extension finished hε x extended fullFeasible good trigger
  exact ⟨⟨input ++ [x], extended⟩, ⟨rfl, stopped⟩, one⟩

theorem online_strategy_of_completionRange {m : ℕ} {ε : ℝ}
    (hε : Admissible ε) (range : CompletionRange ε m) :
    ∃ strategy : OnlinePacking.Strategy m, strategy.Correct (18 - 2 * ε) :=
  (starting_canContinue hε range).exists_strategy (by have := range.1; omega) (by linarith [hε.2])

theorem online_strategy_large {m : ℕ} (large : 64000064 ≤ m) :
    ∃ strategy : OnlinePacking.Strategy m, strategy.Correct (18 - 2 * (1 / 33 : ℝ)) :=
  online_strategy_of_completionRange epsilon_one_over_33_strict.1 ⟨large, Or.inl rfl⟩

theorem eventually_online {ε : ℝ} (hε : Admissible ε) (strict : 0 < 2 - 60 * ε - 6 * ε ^ 2) :
    OnlinePacking.EventuallyOnline ε := by
  obtain ⟨N, bound⟩ := exists_completion_threshold strict
  exact ⟨N, fun m large => online_strategy_of_completionRange hε
    ⟨(bound m large).1, Or.inr ⟨strict, (bound m large).2⟩⟩⟩

theorem manuscript_interval_online {ε : ℝ}
    (lower : (1 : ℝ) / 33 ≤ ε) (upper : ε < 2 * Real.sqrt (19 / 3 : ℝ) - 5) :
    OnlinePacking.EventuallyOnline ε := by
  obtain ⟨hε, strict⟩ := exhaustion_interval_conditions lower upper
  exact eventually_online hε strict

end BinStretching.Starting
