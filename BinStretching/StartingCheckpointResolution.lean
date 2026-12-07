module

public import BinStretching.StartingPhysicalPrefix

/-! # Resolving the proved good situations at the starting-phase checkpoint -/

@[expose] public section

namespace BinStretching.Starting

noncomputable def CompletePhysicalPacking (m : ℕ) (ε : ℝ) (input : List ℝ) : Prop :=
  ∃ final : Fin m → List ℝ,
    PackingRun (fun _ => 18 - 2 * ε) (fun _ => []) input final ∧
    (Starting.items final).Perm input ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
    (∀ b x, x ∈ final b → 0 ≤ x)

theorem Checkpoint.complete_from_continuation {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (final : Fin m → List ℝ)
    (continuation : PackingRun (fun _ => 18 - 2 * ε) checkpoint.final.physical checkpoint.remaining final) :
    CompletePhysicalPacking m ε input := by
  have run := (checkpoint.prefixResult.physical_execution hε).append continuation
  have guarantees := checkpoint.prefixResult.finish_future_guarantees continuation
  simp only [Checkpoint.prefixResult] at run guarantees
  rw [← checkpoint.inputSplit] at run guarantees
  exact ⟨final, run, guarantees⟩

theorem Checkpoint.resolve {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (positive : 0 < m) :
    CompletePhysicalPacking m ε input ∨ Trigger ε checkpoint.final ∨ WeightBased ε checkpoint.final := by
  have future : ListFeasible m (checkpoint.prefixResult.consumed ++ checkpoint.remaining) := by
    simpa only [Checkpoint.prefixResult, ← checkpoint.inputSplit] using feasible
  rcases checkpoint.terminal with done | trigger | simple | weightBased | saturated
  · left
    apply checkpoint.complete_from_continuation hε checkpoint.final.physical
    rw [done]
    exact .nil _
  · exact Or.inr (Or.inl trigger)
  · left
    obtain ⟨final, run, _⟩ := checkpoint.prefixResult.simpleFillUp_future_physical hε checkpoint.remaining future simple.2 simple.1
    exact checkpoint.complete_from_continuation hε final run
  · exact Or.inr (Or.inr weightBased)
  · left
    have weight : (checkpoint.prefixResult.consumed.map (topWeight ε)).sum = 4 * m := by
      rw [← checkpoint.prefixResult.virtual_weight]
      exact saturated
    obtain ⟨final, run, _⟩ := checkpoint.prefixResult.weight_future_physical hε checkpoint.remaining future positive
      (topWeight ε) (Or.inl rfl) weight
    exact checkpoint.complete_from_continuation hε final run


end BinStretching.Starting
