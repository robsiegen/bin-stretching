module

public import BinStretching.StartingFirstFitFrozen

/-! # Checkpoint continuations preserve all bins frozen by the starting phase -/

@[expose] public section

namespace BinStretching.Starting

noncomputable def Checkpoint.FrozenSafeCompletion {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) : Prop :=
  ∃ final : Fin m → List ℝ,
    PackingRun (fun _ => 18 - 2 * ε) (fun _ => []) input final ∧
    (Starting.items final).Perm input ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
    (∀ b x, x ∈ final b → 0 ≤ x) ∧
    (∀ b, checkpoint.final.tag b = .frozen → final b = checkpoint.final.physical b)

theorem Checkpoint.FrozenSafeCompletion.complete {m : ℕ} {ε : ℝ} {input : List ℝ}
    {checkpoint : Checkpoint m ε input} (finished : checkpoint.FrozenSafeCompletion) :
    CompletePhysicalPacking m ε input := by
  obtain ⟨final, run, items, capacity, nonneg, _⟩ := finished
  exact ⟨final, run, items, capacity, nonneg⟩

theorem Checkpoint.complete_from_frozen_continuation {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (final : Fin m → List ℝ)
    (continuation : PackingRun (fun _ => 18 - 2 * ε) checkpoint.final.physical checkpoint.remaining final)
    (frozen : ∀ b, checkpoint.final.tag b = .frozen → final b = checkpoint.final.physical b) :
    checkpoint.FrozenSafeCompletion := by
  have run := (checkpoint.prefixResult.physical_execution hε).append continuation
  have guarantees := checkpoint.prefixResult.finish_future_guarantees continuation
  simp only [Checkpoint.prefixResult] at run guarantees
  rw [← checkpoint.inputSplit] at run guarantees
  exact ⟨final, run, guarantees.1, guarantees.2.1, guarantees.2.2, frozen⟩

theorem Checkpoint.resolve_frozen {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (positive : 0 < m) :
    checkpoint.FrozenSafeCompletion ∨ Trigger ε checkpoint.final ∨ WeightBased ε checkpoint.final := by
  have future : ListFeasible m (checkpoint.prefixResult.consumed ++ checkpoint.remaining) := by
    simpa only [Checkpoint.prefixResult, ← checkpoint.inputSplit] using feasible
  rcases checkpoint.terminal with done | trigger | simple | weightBased | saturated
  · left
    apply checkpoint.complete_from_frozen_continuation hε checkpoint.final.physical
    · rw [done]; exact .nil _
    · intro _ _; rfl
  · exact Or.inr (Or.inl trigger)
  · left
    obtain ⟨final, run, _, _, _, frozen⟩ := checkpoint.prefixResult.simpleFillUp_future_frozen hε checkpoint.remaining future simple
    exact checkpoint.complete_from_frozen_continuation hε final run frozen
  · exact Or.inr (Or.inr weightBased)
  · left
    have weight : (checkpoint.prefixResult.consumed.map (topWeight ε)).sum = 4 * m := by
      rw [← checkpoint.prefixResult.virtual_weight]
      exact saturated
    obtain ⟨final, run, _, _, _, frozen⟩ := checkpoint.prefixResult.weight_future_frozen hε checkpoint.remaining future positive
      (topWeight ε) (Or.inl rfl) weight
    exact checkpoint.complete_from_frozen_continuation hε final run frozen


end BinStretching.Starting
