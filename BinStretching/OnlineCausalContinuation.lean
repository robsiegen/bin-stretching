module

public import BinStretching.OnlineCertifiedMachine

/-! # Causal continuations and switching into an already certified policy -/

@[expose] public section

namespace BinStretching.OnlinePacking

open Starting

/-- There exists a single causal continuation whose initial physical
bins agree EXACTLY with the bins already packed. The continuation must work
for every feasible future arrival sequence. This permits switching policies
without changing earlier assignments; it is stronger than choosing an
unrelated successful packing separately for each complete future input. -/
def CanContinue {m : ℕ} (capacity : ℝ) (past : List ℝ) (physical : Fin m → List ℝ) : Prop :=
  ∃ continuation : CausalContinuation m capacity past, continuation.state [] = physical

theorem CanContinue.advance {m : ℕ} {capacity : ℝ} {past : List ℝ} {physical : Fin m → List ℝ}
    (ready : CanContinue capacity past physical) (x : ℝ) (feasible : ListFeasible m (past ++ [x])) :
    ∃ next, PackingRun (fun _ => capacity) physical [x] next ∧ CanContinue capacity (past ++ [x]) next := by
  obtain ⟨continuation, empty⟩ := ready
  let shifted : CausalContinuation m capacity (past ++ [x]) := {
    state := fun observed => continuation.state ([x] ++ observed)
    step := fun observed y feasible => by
      simpa only [List.append_assoc] using continuation.step ([x] ++ observed) y
        (by simpa only [List.append_assoc] using feasible) }
  refine ⟨continuation.state [x], ?_, shifted, by simp only [shifted, List.append_nil]⟩
  simpa only [List.nil_append, empty] using continuation.step [] x (by simpa using feasible)

/-- A locally certified policy may continue with its own transition or switch
to any causal continuation whose initial physical bins agree exactly. -/
theorem canContinue_of_progress {m : ℕ} {capacity : ℝ} {past : List ℝ}
    {α : Type} (physical : α → Fin m → List ℝ) (initial : α)
    (valid : List ℝ → α → Prop) (initialValid : valid [] initial)
    (progress : ∀ observed state x, valid observed state → ListFeasible m (past ++ (observed ++ [x])) →
      (∃ next, valid (observed ++ [x]) next ∧
        PackingRun (fun _ => capacity) (physical state) [x] (physical next)) ∨
      CanContinue capacity (past ++ observed) (physical state)) :
    CanContinue capacity past (physical initial) := by
  classical
  let State := Sum α (Fin m → List ℝ)
  let bins : State → Fin m → List ℝ := Sum.elim physical id
  let invariant : List ℝ → State → Prop := fun observed state =>
    match state with
    | .inl state => valid observed state
    | .inr state => CanContinue capacity (past ++ observed) state
  have localProgress : ∀ observed state x, invariant observed state → ListFeasible m (past ++ (observed ++ [x])) →
      ∃ next, invariant (observed ++ [x]) next ∧ PackingRun (fun _ => capacity) (bins state) [x] (bins next) := by
    intro observed state x certified feasible
    have currentFeasible : ListFeasible m ((past ++ observed) ++ [x]) := by
      simpa only [List.append_assoc] using feasible
    cases state with
    | inl state =>
      rcases progress observed state x certified feasible with direct | ready
      · obtain ⟨next, certified, execution⟩ := direct
        exact ⟨.inl next, certified, execution⟩
      · obtain ⟨next, execution, ready⟩ := ready.advance x currentFeasible
        exact ⟨.inr next, by simpa only [invariant, List.append_assoc] using ready, execution⟩
    | inr state =>
      obtain ⟨next, execution, ready⟩ := CanContinue.advance certified x currentFeasible
      exact ⟨.inr next, by simpa only [invariant, List.append_assoc] using ready, execution⟩
  let machine : CertifiedMachine m capacity past :=
    ⟨State, bins, .inl initial, invariant, initialValid, localProgress⟩
  exact ⟨machine.continuation, rfl⟩

theorem CanContinue.exists_strategy {m : ℕ} {capacity : ℝ}
    (ready : CanContinue capacity [] (fun _ : Fin m => []))
    (positive : 0 < m) (nonneg : 0 ≤ capacity) : ∃ strategy : Strategy m, strategy.Correct capacity := by
  obtain ⟨continuation, empty⟩ := ready
  exact exists_strategy_of_physical_evolution positive nonneg
    ⟨continuation, empty⟩

end BinStretching.OnlinePacking
