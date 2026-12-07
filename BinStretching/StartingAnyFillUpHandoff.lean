module

public import BinStretching.StartingLiveBins
public import BinStretching.FillUpPhysicalContinuation
public import BinStretching.FirstFitExactPhysical

/-! # Exact physical handoff for an arbitrary certified fill-up result

This interface is independent of the function used to construct the result.
It therefore applies to the causal single-arrival driver as well as the
existence-based driver.
-/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

structure AnyFillUpHandoff {m : ℕ} {ε initialΦ : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder) where
  physical : Fin m → List ℝ
  execution : PackingRun (fun _ => 18 - 2 * ε) result.final.physical fill.consumed.reverse physical
  locations : ∀ i, physical (liveAddress ε result.final i) =
    fill.final.prepared.state.base.physical.packing.bins i ++ result.final.physical (liveAddress ε result.final i)
  outside : ∀ b, (∀ i, liveAddress ε result.final i ≠ b) → physical b = result.final.physical b

section
variable {m : ℕ} {ε initialΦ : ℝ} {input future : List ℝ}
  (result : Starting.Result m ε input) (hε : Admissible ε)
  (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
    initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)

theorem Result.any_handoff_exists : Nonempty (AnyFillUpHandoff result hε fill) := by
  obtain ⟨physical, execution, locations, outside⟩ := fill.physical_on (liveAddress ε result.final)
    result.final.physical result.live_physical_upper
  exact ⟨⟨physical, execution, locations, outside⟩⟩

variable {result hε fill}

theorem AnyFillUpHandoff.frozen (handoff : AnyFillUpHandoff result hε fill)
    (b : Fin m) (frozen : result.final.tag b = .frozen) : handoff.physical b = result.final.physical b := by
  apply handoff.outside b
  intro i same
  exact liveAddress_active ε result.final i (same ▸ frozen)


theorem AnyFillUpHandoff.full_execution (handoff : AnyFillUpHandoff result hε fill) :
    PackingRun (fun _ => 18 - 2 * ε) (fun _ => [])
      (result.consumed ++ fill.consumed.reverse) handoff.physical :=
  (result.physical_execution hε).append handoff.execution

theorem AnyFillUpHandoff.input_conserved (_handoff : AnyFillUpHandoff result hε fill) :
    result.consumed ++ future = (result.consumed ++ fill.consumed.reverse) ++ fill.remaining := by
  exact (congrArg (List.append result.consumed) fill.input_conserved).trans (List.append_assoc _ _ _).symm

theorem AnyFillUpHandoff.guarantees (handoff : AnyFillUpHandoff result hε fill) :
    (Starting.items handoff.physical).Perm (result.consumed ++ fill.consumed.reverse) ∧
      (∀ b, (handoff.physical b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ handoff.physical b → 0 ≤ x) := by
  refine ⟨?_, handoff.execution.capacity result.capacity,
    handoff.execution.nonneg result.history.state.ready.physical.1⟩
  have contents := handoff.full_execution.items
  have empty : Starting.items (fun _ : Fin m => ([] : List ℝ)) = [] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  simpa only [empty, List.append_nil] using contents

end
end BinStretching.Starting
