module

public import BinStretching.StartingFillUpOnlineHandoff
public import BinStretching.StartingUniformExhaustion

/-! # The counted-volume handoff has a uniform causal continuation

Each successor is certified from the observed prefix and current item.
Exhaustion switches to the weight-saturated small-item continuation without
changing any previous physical assignment.
-/

@[expose] public section

namespace BinStretching.Starting

open OnlinePacking FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.fillUp_canContinue {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (feasiblePast : ListFeasible m checkpoint.consumed)
    (trigger : Trigger ε checkpoint.final) (range : CompletionRange ε m) :
    CanContinue (18 - 2 * ε) checkpoint.consumed checkpoint.final.physical := by
  classical
  let result := checkpoint.transitionResult trigger
  let initialΦ := 12 * (m : ℝ) - checkpoint.consumed.sum
  let Fill := fun future => FillUpPolicy.Result (liveInitial ε checkpoint.final)
    (result.liveCredit hε) initialΦ ε (liveUnused ε checkpoint.final) (liveClasses ε checkpoint.final)
    future result.liveOrder
  let base : Fill [] := fillUp _ _ _ _ _ _ [] hε (result.live_geometry hε) (result.live_capacity hε)
    result.live_empty_initial (by have bound := feasiblePast.volume; change 0 ≤ 12 * (m : ℝ) - checkpoint.consumed.sum; linarith)
    (result.live_budget hε trigger) (by simp) (by have bound := feasiblePast.volume; change (0 : ℝ) ≤ 12 * (m : ℝ) - checkpoint.consumed.sum; linarith)
    result.liveOrder
  let State := Σ future : List ℝ, Fill future
  let physical := fun state : State => state.2.final.physical (liveAddress ε checkpoint.final) checkpoint.final.physical
  let valid := fun observed (state : State) => state.1 = observed ∧ state.2.remaining = []
  have initialPhysical : physical ⟨[], base⟩ = checkpoint.final.physical := by
    let handoff := result.canonical_handoff hε base
    have consumed : base.consumed = [] := by
      have split := base.input_conserved
      have empty := (List.append_eq_nil_iff.mp split.symm).1
      exact List.reverse_eq_nil_iff.mp empty
    have run := handoff.execution
    rw [consumed, List.reverse_nil] at run
    have nil_unique : ∀ {a b : Fin m → List ℝ}, PackingRun (fun _ => 18 - 2 * ε) a [] b → b = a := by
      intro a b execution
      cases execution
      rfl
    have empty := nil_unique run
    dsimp only [handoff] at empty
    rw [result.canonical_handoff_physical hε base] at empty
    exact empty
  rw [← initialPhysical]
  apply canContinue_of_progress physical (⟨[], base⟩ : State) valid ⟨rfl, base.empty_input_remaining⟩
  intro observed state x certified feasible
  rcases state with ⟨future, current⟩
  rcases certified with ⟨rfl, finished⟩
  have size := feasible.item_bounds x (by simp)
  have within : x ≤ current.final.prepared.state.base.physical.packing.Φ := by
    rw [current.finished_budget finished]
    have volume := feasible.volume
    simp only [List.sum_append, List.sum_singleton] at volume
    dsimp only [initialΦ]
    linarith
  have nonneg : ∀ y ∈ [x], 0 ≤ y := by simpa using size.1
  cases advanceOne current.assumptions current.final x size.1 within size.2 with
  | packed next execution stageComplete =>
    left
    let later : SequentialResult current.final [x] := ⟨_, next, [], execution, Or.inl rfl, stageComplete⟩
    let after := current.resume finished later
    refine ⟨⟨future ++ [x], after⟩, ⟨rfl, rfl⟩, ?_⟩
    exact execution.physical_finished hε (result.live_capacity hε) (liveAddress ε checkpoint.final)
      checkpoint.final.physical result.live_physical_upper nonneg
  | stopped next execution exhausted stageComplete =>
    right
    let later : SequentialResult current.final [x] := ⟨_, next, [x], execution, Or.inr exhausted, stageComplete⟩
    let after := current.resume finished later
    have saturated := checkpoint.anyFillUp_exhausted_top_weight hε trigger initialΦ after feasible range exhausted
    let handoff := result.canonical_handoff hε after
    have ready := handoff.saturated_canContinue (by have := range.1; omega) saturated
    have same := execution.physical_waiting hε (result.live_capacity hε) (liveAddress ε checkpoint.final)
      checkpoint.final.physical result.live_physical_upper nonneg
    have consumed : future = current.consumed.reverse := current.finished_input finished
    change CanContinue (18 - 2 * ε) (checkpoint.consumed ++ future)
      (current.final.physical (liveAddress ε checkpoint.final) checkpoint.final.physical)
    dsimp only [handoff] at ready
    rw [result.canonical_handoff_physical hε after] at ready
    change CanContinue (18 - 2 * ε) (checkpoint.consumed ++ current.consumed.reverse)
      (next.physical (liveAddress ε checkpoint.final) checkpoint.final.physical) at ready
    rw [same, ← consumed] at ready
    exact ready

end BinStretching.Starting
