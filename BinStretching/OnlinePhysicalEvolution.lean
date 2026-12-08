module

public import BinStretching.OnlineContinuation
public import Mathlib.Data.List.GetD

/-! # Extracting a causal strategy from consistent physical prefix states

A physical evolution supplies the bins after each observed input prefix and
a certified single insertion for each feasible next arrival. This is enough
to obtain the strategy and its assignment-capacity theorem. Equal-sized
items retain their distinct arrival positions.
-/

@[expose] public section

namespace BinStretching.OnlinePacking

open scoped BigOperators

noncomputable def Strategy.prefixLoad {m : ℕ} (strategy : Strategy m) (xs : List ℝ) (b : Fin m) : ℝ :=
  ∑ i ∈ Finset.range xs.length, if strategy (xs.take i) (xs.getD i 0) = b then xs.getD i 0 else 0

theorem Strategy.prefixLoad_eq_assignment {m : ℕ} (strategy : Strategy m) (xs : List ℝ) (b : Fin m) :
    strategy.prefixLoad xs b = binSum (strategy.assignment xs) xs.get b := by
  classical
  rw [Strategy.prefixLoad, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [List.getD_eq_get, Strategy.assignment]
  rfl

theorem Strategy.prefixLoad_append {m : ℕ} (strategy : Strategy m) (xs : List ℝ) (x : ℝ) (b : Fin m) :
    strategy.prefixLoad (xs ++ [x]) b = strategy.prefixLoad xs b + if strategy xs x = b then x else 0 := by
  classical
  simp only [Strategy.prefixLoad, List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i member
    have bound := Finset.mem_range.mp member
    rw [List.take_append_of_le_length bound.le, List.getD_append xs [x] 0 i bound]
  · rw [List.take_append_of_le_length (le_refl xs.length), List.take_length,
      List.getD_append_right xs [x] 0 xs.length (le_refl _)]
    simp

/-- The special case of `CausalContinuation` used for a complete algorithm:
there is no previously packed input, and the initial bins are empty. The
state function and single-insertion rule are inherited from that shared
contract; `empty` is the only additional condition. -/
structure PhysicalEvolution (m : ℕ) (capacity : ℝ) extends CausalContinuation m capacity [] where
  empty : state [] = fun _ => []

theorem packingRun_singleton {m : ℕ} {capacity : Fin m → ℝ} {before after : Fin m → List ℝ} {x : ℝ}
    (run : Starting.PackingRun capacity before [x] after) :
    ∃ b, 0 ≤ x ∧ (before b).sum + x ≤ capacity b ∧ after = Function.update before b (x :: before b) := by
  cases run with
  | cons b x nonneg fits later =>
    cases later
    exact ⟨b, nonneg, fits, rfl⟩

noncomputable def PhysicalEvolution.strategy {m : ℕ} {capacity : ℝ}
    (evolution : PhysicalEvolution m capacity) (positive : 0 < m) : Strategy m := by
  classical
  exact fun past x => if feasible : ListFeasible m (past ++ [x]) then
    Classical.choose (packingRun_singleton (evolution.step past x feasible)) else ⟨0, positive⟩

theorem PhysicalEvolution.strategy_update {m : ℕ} {capacity : ℝ}
    (evolution : PhysicalEvolution m capacity) (positive : 0 < m) (past : List ℝ) (x : ℝ)
    (feasible : ListFeasible m (past ++ [x])) :
    evolution.state (past ++ [x]) = Function.update (evolution.state past)
      (evolution.strategy positive past x) (x :: evolution.state past (evolution.strategy positive past x)) := by
  simp only [PhysicalEvolution.strategy, dite_eq_left feasible]
  exact (Classical.choose_spec (packingRun_singleton (evolution.step past x feasible))).2.2

theorem PhysicalEvolution.capacity {m : ℕ} {capacity : ℝ}
    (evolution : PhysicalEvolution m capacity) (nonnegCapacity : 0 ≤ capacity)
    (xs : List ℝ) (feasible : ListFeasible m xs) : ∀ b, (evolution.state xs b).sum ≤ capacity := by
  have run := evolution.toCausalContinuation.append [] xs feasible
  exact run.capacity (by simpa only [evolution.empty, List.sum_nil] using fun _ : Fin m => nonnegCapacity)

theorem PhysicalEvolution.strategy_load {m : ℕ} {capacity : ℝ}
    (evolution : PhysicalEvolution m capacity) (positive : 0 < m)
    (xs : List ℝ) (feasible : ListFeasible m xs) (b : Fin m) :
    (evolution.strategy positive).prefixLoad xs b = (evolution.state xs b).sum := by
  classical
  induction xs using List.reverseRecOn with
  | nil => simp only [Strategy.prefixLoad, List.length_nil, Finset.range_zero, Finset.sum_empty,
      evolution.empty, List.sum_nil]
  | append_singleton past x ih =>
    rw [Strategy.prefixLoad_append, ih feasible.prefix, evolution.strategy_update positive past x feasible]
    by_cases same : evolution.strategy positive past x = b
    · subst b
      simp only [Function.update_self, ↓reduceIte, List.sum_cons, add_comm]
    · rw [Function.update_of_ne (Ne.symm same)]
      simp only [same, ↓reduceIte, add_zero]

theorem PhysicalEvolution.strategy_correct {m : ℕ} {capacity : ℝ}
    (evolution : PhysicalEvolution m capacity) (positive : 0 < m) (nonnegCapacity : 0 ≤ capacity) :
    (evolution.strategy positive).Correct capacity := by
  intro xs feasible b
  rw [← Strategy.prefixLoad_eq_assignment, evolution.strategy_load positive xs feasible b]
  exact evolution.capacity nonnegCapacity xs feasible b

theorem exists_strategy_of_physical_evolution {m : ℕ} {capacity : ℝ}
    (positive : 0 < m) (nonnegCapacity : 0 ≤ capacity) (evolution : PhysicalEvolution m capacity) :
    ∃ strategy : Strategy m, strategy.Correct capacity :=
  ⟨evolution.strategy positive, evolution.strategy_correct positive nonnegCapacity⟩

end BinStretching.OnlinePacking
