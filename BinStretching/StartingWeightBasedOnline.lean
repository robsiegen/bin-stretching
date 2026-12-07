module

public import BinStretching.StartingWeightOnline
public import BinStretching.StartingFallbackOnline
public import BinStretching.StartingWeightBasedCompletion

/-! # The entire weight-based good situation admits a uniform online policy -/

@[expose] public section

namespace BinStretching.Starting

open OnlinePacking

theorem Result.weightBased_canContinue {m : ℕ} {ε : ℝ} {input : List ℝ}
    (before : Result m ε input) (hε : Admissible ε) (positive : 0 < m)
    (good : WeightBased ε before.final) :
    CanContinue (18 - 2 * ε) before.consumed before.final.physical := by
  let State := Σ input : List ℝ, Result m ε input
  let physical := fun state : State => state.2.final.physical
  let valid := fun observed (state : State) =>
    state.2.consumed = before.consumed ++ observed ∧
      FirstFitAvoidingTrace ε before.final observed state.2.final
  apply canContinue_of_progress physical (⟨input, before⟩ : State) valid
    ⟨by simp, .nil _⟩
  intro observed state x certified feasible
  let current := state.2
  have currentFeasible : ListFeasible m (current.consumed ++ [x]) := by
    rw [certified.1]
    simpa only [List.append_assoc] using feasible
  by_cases firstFit : FirstFitGood ε current.final
  · right
    simpa only [← certified.1] using current.firstFitGood_canContinue hε firstFit
  by_cases saturated : TopSaturated ε current.final
  · right
    have weight : 4 * m ≤ (current.consumed.map (topWeight ε)).sum := by
      rw [← current.virtual_weight]
      exact saturated.ge
    simpa only [← certified.1] using current.weight_canContinue hε positive (topWeight ε) (Or.inl rfl) weight
  by_cases empty : ∃ b, current.final.tag b = .empty
  · left
    have size := currentFeasible.item_bounds x (by simp)
    obtain ⟨next, step, _⟩ := current.history.state.progress hε size.1 size.2 empty
    let after := current.afterPrescribed hε size.1 next step
    refine ⟨⟨_, after⟩, ⟨?_, ?_⟩, advance_physical_run current.history.state.ready size.1 step⟩
    · change current.consumed ++ [x] = before.consumed ++ (observed ++ [x])
      rw [certified.1, List.append_assoc]
    · exact certified.2.append (.cons firstFit step (.nil next))
  · right
    have certificate := before.fallback_certificate current hε good certified.2 currentFeasible.prefix empty saturated
    simpa only [← certified.1, Fallback.ofStarting, current, physical] using certificate.canContinue hε positive

end BinStretching.Starting
