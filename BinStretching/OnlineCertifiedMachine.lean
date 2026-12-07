module

public import BinStretching.OnlinePhysicalEvolution

/-! # Local certified transitions construct a single causal online strategy

The successor is chosen only from the current state and observed arrival.
No choice is made from the unseen remainder of an input sequence.
-/

@[expose] public section

namespace BinStretching.OnlinePacking

open Starting

/-- An internal-state description from which a single causal policy is
constructed. `initial` is fixed before the future input. `valid` relates an
observed continuation to an internal state. For every valid state and
feasible next arrival, `progress` provides a successor and exactly one
physical insertion. Its existential choice uses the observed prefix and
current item only. It does not choose a completed packing from an unseen
suffix. Internal state and proof certificates may contain more information
than the physical bin contents. -/
structure CertifiedMachine (m : ℕ) (capacity : ℝ) (past : List ℝ) where
  State : Type
  physical : State → Fin m → List ℝ
  initial : State
  valid : List ℝ → State → Prop
  initial_valid : valid [] initial
  progress : ∀ observed state x, valid observed state → ListFeasible m (past ++ (observed ++ [x])) →
    ∃ next, valid (observed ++ [x]) next ∧
      PackingRun (fun _ => capacity) (physical state) [x] (physical next)

section
variable {m : ℕ} {capacity : ℝ} {past : List ℝ}

/-- Choose a certified successor from the current state and observed arrival.
Classical choice makes this a mathematical function of those arguments.
Outside the invariant/offline promise it returns the old state; correctness
is required only where that promise and the invariant hold. -/
noncomputable def CertifiedMachine.next (machine : CertifiedMachine m capacity past)
    (observed : List ℝ) (state : machine.State) (x : ℝ) : machine.State := by
  classical
  exact if allowed : machine.valid observed state ∧ ListFeasible m (past ++ (observed ++ [x])) then
    Classical.choose (machine.progress observed state x allowed.1 allowed.2) else state

theorem CertifiedMachine.next_spec (machine : CertifiedMachine m capacity past)
    (observed : List ℝ) (state : machine.State) (x : ℝ)
    (valid : machine.valid observed state) (feasible : ListFeasible m (past ++ (observed ++ [x]))) :
    machine.valid (observed ++ [x]) (machine.next observed state x) ∧
      PackingRun (fun _ => capacity) (machine.physical state) [x]
        (machine.physical (machine.next observed state x)) := by
  simp only [CertifiedMachine.next, dite_eq_left (And.intro valid feasible)]
  exact Classical.choose_spec (machine.progress observed state x valid feasible)

noncomputable def CertifiedMachine.runReverse (machine : CertifiedMachine m capacity past) :
    List ℝ → machine.State
  | [] => machine.initial
  | x :: reversed => machine.next reversed.reverse (machine.runReverse reversed) x

noncomputable def CertifiedMachine.run (machine : CertifiedMachine m capacity past)
    (observed : List ℝ) : machine.State := machine.runReverse observed.reverse


theorem CertifiedMachine.run_append_one (machine : CertifiedMachine m capacity past)
    (observed : List ℝ) (x : ℝ) :
    machine.run (observed ++ [x]) = machine.next observed (machine.run observed) x := by
  simp only [CertifiedMachine.run, List.reverse_append, List.reverse_singleton, List.singleton_append,
    CertifiedMachine.runReverse, List.reverse_reverse]

theorem CertifiedMachine.run_valid (machine : CertifiedMachine m capacity past)
    (observed : List ℝ) (feasible : ListFeasible m (past ++ observed)) :
    machine.valid observed (machine.run observed) := by
  induction observed using List.reverseRecOn with
  | nil => exact machine.initial_valid
  | append_singleton observed x ih =>
    have earlierFeasible : ListFeasible m (past ++ observed) := by
      apply ListFeasible.prefix (rest := [x])
      simpa only [List.append_assoc] using feasible
    rw [machine.run_append_one]
    exact (machine.next_spec observed _ x (ih earlierFeasible) feasible).1

theorem CertifiedMachine.run_step (machine : CertifiedMachine m capacity past)
    (observed : List ℝ) (x : ℝ) (feasible : ListFeasible m (past ++ (observed ++ [x]))) :
    PackingRun (fun _ => capacity) (machine.physical (machine.run observed)) [x]
      (machine.physical (machine.run (observed ++ [x]))) := by
  have earlierFeasible : ListFeasible m (past ++ observed) := by
    apply ListFeasible.prefix (rest := [x])
    simpa only [List.append_assoc] using feasible
  rw [machine.run_append_one]
  exact (machine.next_spec observed _ x (machine.run_valid observed earlierFeasible) feasible).2

noncomputable def CertifiedMachine.continuation {m : ℕ} {capacity : ℝ} {past : List ℝ}
    (machine : CertifiedMachine m capacity past) : CausalContinuation m capacity past where
  state observed := machine.physical (machine.run observed)
  step := machine.run_step


end

noncomputable def CertifiedMachine.evolution {m : ℕ} {capacity : ℝ}
    (machine : CertifiedMachine m capacity []) (empty : machine.physical machine.initial = fun _ => []) :
    PhysicalEvolution m capacity where
  toCausalContinuation := machine.continuation
  empty := empty

theorem CertifiedMachine.exists_strategy {m : ℕ} {capacity : ℝ}
    (machine : CertifiedMachine m capacity []) (empty : machine.physical machine.initial = fun _ => [])
    (positive : 0 < m) (nonneg : 0 ≤ capacity) :
    ∃ strategy : Strategy m, strategy.Correct capacity :=
  exists_strategy_of_physical_evolution positive nonneg (machine.evolution empty)

end BinStretching.OnlinePacking
