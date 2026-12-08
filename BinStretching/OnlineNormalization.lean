module

public import BinStretching.OnlinePhysicalEvolution

/-! # Scaling causal strategies to the manuscript's unit offline capacity -/

@[expose] public section

namespace BinStretching.OnlinePacking

open scoped BigOperators

/-- The offline promise in the statement's usual units: all sizes are
strictly positive and the complete list can be assigned to at most `m` bins of
capacity 1. This is an existence assumption about an offline packing.
Each list position is assigned once, with no splitting or discarded items.
Individual sizes at most 1 follow from this promise. The existence witness
is not an argument of `Strategy`. -/
def UnitFeasible (m : ℕ) (xs : List ℝ) : Prop :=
  (∀ i : Fin xs.length, 0 < xs.get i) ∧
    ∃ assignment : Fin xs.length → Fin m, ∀ b, binSum assignment xs.get b ≤ 1

/-- A fixed online strategy keeps every bin's load at most `ratio`
on every unit-feasible finite input. The same guarantee applies to each
prefix because every prefix of a feasible input is feasible. Online
consistency comes from `Strategy.assignment`, not from a separate choice
of a packing for each complete input. -/
def Strategy.UnitCorrect {m : ℕ} (ratio : ℝ) (strategy : Strategy m) : Prop :=
  ∀ xs, UnitFeasible m xs → ∀ b, binSum (strategy.assignment xs) xs.get b ≤ ratio

/-- Convert a capacity-12 strategy to unit offline capacity: multiply
only the observed sizes and current arrival by 12, then use the same named
bin. This preserves the information available to the online rule. Dividing
its load bound `18 - 2 * ε` by 12 gives `3 / 2 - ε / 6`. -/
def Strategy.normalized {m : ℕ} (strategy : Strategy m) : Strategy m :=
  fun observed x => strategy (observed.map (fun y => 12 * y)) (12 * x)

theorem UnitFeasible.scaled {m : ℕ} {xs : List ℝ} (feasible : UnitFeasible m xs) :
    ListFeasible m (xs.map (fun x => 12 * x)) := by
  classical
  obtain ⟨positive, assignment, capacity⟩ := feasible
  refine ⟨?_, fun i => assignment ⟨i.val, by simpa using i.isLt⟩, ?_⟩
  · intro i
    simp only [List.get_eq_getElem, List.getElem_map]
    exact mul_pos (by norm_num) (positive ⟨i.val, by simpa using i.isLt⟩)
  · intro b
    have bound := mul_le_mul_of_nonneg_left (capacity b) (show (0 : ℝ) ≤ 12 by norm_num)
    simp only [binSum, List.get_eq_getElem, List.getElem_map]
    have same := Fintype.sum_equiv (finCongr (List.length_map (f := fun x : ℝ => 12 * x) (as := xs)))
      (fun i : Fin (xs.map (fun x => 12 * x)).length =>
        if assignment ⟨i.val, by simpa using i.isLt⟩ = b then 12 * xs[i.val] else 0)
      (fun i : Fin xs.length => if assignment i = b then 12 * xs[i.val] else 0) (by intro i; rfl)
    rw [same]
    simpa only [binSum, List.get_eq_getElem, Finset.mul_sum, mul_ite, mul_zero, mul_one] using bound

theorem Strategy.normalized_load {m : ℕ} (strategy : Strategy m) (xs : List ℝ) (b : Fin m) :
    strategy.prefixLoad (xs.map (fun x => 12 * x)) b = 12 * strategy.normalized.prefixLoad xs b := by
  classical
  induction xs using List.reverseRecOn with
  | nil => simp only [List.map_nil, Strategy.prefixLoad, List.length_nil, Finset.range_zero, Finset.sum_empty, mul_zero]
  | append_singleton past x ih =>
    rw [List.map_append, List.map_singleton, Strategy.prefixLoad_append, Strategy.prefixLoad_append, ih]
    change 12 * strategy.normalized.prefixLoad past b +
      (if strategy (past.map (fun y => 12 * y)) (12 * x) = b then 12 * x else 0) =
      12 * (strategy.normalized.prefixLoad past b +
        if strategy (past.map (fun y => 12 * y)) (12 * x) = b then x else 0)
    split_ifs <;> ring

theorem Strategy.Correct.normalized {m : ℕ} {capacity : ℝ} {strategy : Strategy m}
    (correct : strategy.Correct capacity) : strategy.normalized.UnitCorrect (capacity / 12) := by
  intro xs feasible b
  have bound := correct (xs.map (fun x => 12 * x)) feasible.scaled b
  rw [← Strategy.prefixLoad_eq_assignment, strategy.normalized_load] at bound
  rw [← Strategy.prefixLoad_eq_assignment]
  linarith

theorem normalized_ratio (ε : ℝ) : (18 - 2 * ε) / 12 = 3 / 2 - ε / 6 := by ring

end BinStretching.OnlinePacking
