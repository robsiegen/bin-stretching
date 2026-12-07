module

public import BinStretching.StartingAnyFillUpContinuation
public import BinStretching.StartingWeightOnline
public import BinStretching.FillUpResultResume

/-! # Canonical fill-up handoffs and their causal saturated continuation -/

@[expose] public section

namespace BinStretching.Starting

open OnlinePacking FillUpPolicy RuleOne RuleOne.Controller
open scoped BigOperators

section
variable {m : ℕ} {ε initialΦ : ℝ} {input future : List ℝ}
  (result : Starting.Result m ε input) (hε : Admissible ε)
  (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
    initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)

noncomputable def Result.canonical_handoff : AnyFillUpHandoff result hε fill := by
  have witness := Classical.choice (result.any_handoff_exists hε fill)
  have same : witness.physical = fill.final.physical (liveAddress ε result.final) result.final.physical :=
    projectPhysical_unique _ _ _ _ witness.locations witness.outside
  refine ⟨fill.final.physical (liveAddress ε result.final) result.final.physical, ?_,
    projectPhysical_locations _ _ _, projectPhysical_outside _ _ _⟩
  rw [← same]
  exact witness.execution

theorem Result.canonical_handoff_physical :
    (result.canonical_handoff hε fill).physical =
      fill.final.physical (liveAddress ε result.final) result.final.physical := rfl

variable {result hε fill}

theorem AnyFillUpHandoff.saturated_canContinue (handoff : AnyFillUpHandoff result hε fill)
    (positive : 0 < m)
    (saturated : 4 * m ≤ (result.consumed.map (topWeight ε)).sum + (fill.consumed.map (topWeight ε)).sum) :
    CanContinue (18 - 2 * ε) (result.consumed ++ fill.consumed.reverse) handoff.physical := by
  obtain ⟨frozenHigh, physicalUpper, volume⟩ := handoff.smallState_invariants
  apply weight_saturated_canContinue hε positive handoff.smallState
    (fun b => result.final.tag b = .frozen) frozenHigh physicalUpper volume (topWeight ε) (Or.inl rfl)
  simpa only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse] using saturated


end
end BinStretching.Starting
