module

public import BinStretching.StartingTwoPhase
public import BinStretching.StartingAnyFillUpContinuation

/-! # A saturated fill-up prefix admits a physical continuation preserving frozen bins -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem FillUpHandoff.weight_saturated_continuation {m : ℕ} {ε : ℝ} {input : List ℝ}
    {result : Result m ε input} {hε : Admissible ε} {feasible : ListFeasible m input}
    {trigger : Trigger ε result.final} (handoff : FillUpHandoff result hε feasible trigger)
    (positive : 0 < m)
    (saturated : 4 * m ≤ (result.consumed.map (topWeight ε)).sum +
      ((result.toFillUp hε feasible trigger).consumed.map (topWeight ε)).sum) :
    ∃ final : Fin m → List ℝ,
      PackingRun (fun _ => 18 - 2 * ε) handoff.physical
        (result.toFillUp hε feasible trigger).remaining final ∧
      (∀ b, result.final.tag b = .frozen → final b = handoff.physical b) := by
  have continued := handoff.toAny.weight_saturated_small_run positive
    (by simpa only [← result.inputSplit] using feasible) saturated
  exact ⟨_, continued⟩


theorem FillUpHandoff.weight_saturated_completion {m : ℕ} {ε : ℝ} {input : List ℝ}
    {result : Result m ε input} {hε : Admissible ε} {feasible : ListFeasible m input}
    {trigger : Trigger ε result.final} (handoff : FillUpHandoff result hε feasible trigger)
    (positive : 0 < m)
    (saturated : 4 * m ≤ (result.consumed.map (topWeight ε)).sum +
      ((result.toFillUp hε feasible trigger).consumed.map (topWeight ε)).sum) :
    ∃ final : Fin m → List ℝ,
      PackingRun (fun _ => 18 - 2 * ε) (fun _ => []) input final ∧
      (Starting.items final).Perm input ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ final b → 0 ≤ x) ∧
      (∀ b, result.final.tag b = .frozen → final b = result.final.physical b) := by
  obtain ⟨final, continuation, frozen⟩ := handoff.weight_saturated_continuation positive saturated
  have split := handoff.input_conserved
  have run := handoff.full_execution.append continuation
  rw [← split] at run
  have contents := run.items
  have empty : Starting.items (fun _ : Fin m => ([] : List ℝ)) = [] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  simp only [empty, List.append_nil] at contents
  exact ⟨final, run, contents, continuation.capacity handoff.guarantees.2.1,
    continuation.nonneg handoff.guarantees.2.2, fun b old => (frozen b old).trans (handoff.frozen b old)⟩

end BinStretching.Starting
