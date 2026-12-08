module

public import BinStretching.OnlineUnitInput

/-! # The chosen strategy has an irreversible physical insertion execution

The physical bins are defined directly from the strategy's decisions. An
extension uses the exact preceding bins and inserts the current item once.
-/

@[expose] public section

namespace BinStretching.OnlinePacking

open Starting

noncomputable def Strategy.binsReverse {m : ℕ} (strategy : Strategy m) : List ℝ → Fin m → List ℝ
  | [] => fun _ => []
  | x :: reversed =>
      let before := strategy.binsReverse reversed
      let b := strategy reversed.reverse x
      Function.update before b (x :: before b)

noncomputable def Strategy.physicalBins {m : ℕ} (strategy : Strategy m) (xs : List ℝ) : Fin m → List ℝ :=
  strategy.binsReverse xs.reverse

theorem Strategy.physicalBins_empty {m : ℕ} (strategy : Strategy m) :
    strategy.physicalBins [] = fun _ => [] := rfl

theorem Strategy.physicalBins_append_one {m : ℕ} (strategy : Strategy m) (past : List ℝ) (x : ℝ) :
    strategy.physicalBins (past ++ [x]) = Function.update (strategy.physicalBins past)
      (strategy past x) (x :: strategy.physicalBins past (strategy past x)) := by
  simp only [Strategy.physicalBins, List.reverse_append, List.reverse_singleton, List.singleton_append,
    Strategy.binsReverse, List.reverse_reverse]

theorem Strategy.physicalBins_load {m : ℕ} (strategy : Strategy m) (xs : List ℝ) (b : Fin m) :
    (strategy.physicalBins xs b).sum = strategy.prefixLoad xs b := by
  classical
  induction xs using List.reverseRecOn with
  | nil => simp only [Strategy.physicalBins_empty, List.sum_nil, Strategy.prefixLoad,
      List.length_nil, Finset.range_zero, Finset.sum_empty]
  | append_singleton past x ih =>
    rw [strategy.physicalBins_append_one, Strategy.prefixLoad_append]
    by_cases same : strategy past x = b
    · subst b
      simp only [Function.update_self, List.sum_cons, ih, ↓reduceIte, add_comm]
    · simp only [Function.update_of_ne (Ne.symm same), ih, same, ↓reduceIte, add_zero]

theorem Strategy.UnitCorrect.physical_step {m : ℕ} {ratio : ℝ} {strategy : Strategy m}
    (correct : strategy.UnitCorrect ratio) (past : List ℝ) (x : ℝ)
    (feasible : UnitFeasible m (past ++ [x])) :
    PackingRun (fun _ => ratio) (strategy.physicalBins past) [x] (strategy.physicalBins (past ++ [x])) := by
  classical
  have size := feasible.item_bounds x (by simp)
  have bound := correct (past ++ [x]) feasible (strategy past x)
  rw [← Strategy.prefixLoad_eq_assignment, Strategy.prefixLoad_append] at bound
  simp only [↓reduceIte] at bound
  rw [strategy.physicalBins_append_one]
  exact .cons (strategy past x) x size.1.le (by simpa only [strategy.physicalBins_load] using bound) (.nil _)

theorem Strategy.UnitCorrect.physical_continuation {m : ℕ} {ratio : ℝ} {strategy : Strategy m}
    (correct : strategy.UnitCorrect ratio) (past future : List ℝ)
    (feasible : UnitFeasible m (past ++ future)) :
    PackingRun (fun _ => ratio) (strategy.physicalBins past) future (strategy.physicalBins (past ++ future)) := by
  induction future using List.reverseRecOn with
  | nil => simpa only [List.append_nil] using PackingRun.nil (strategy.physicalBins past)
  | append_singleton future x ih =>
    have full : UnitFeasible m ((past ++ future) ++ [x]) := by
      simpa only [List.append_assoc] using feasible
    have earlier := ih full.prefix
    have last := correct.physical_step (past ++ future) x full
    simpa only [List.append_assoc] using earlier.append last

theorem Strategy.UnitCorrect.physical_execution {m : ℕ} {ratio : ℝ} {strategy : Strategy m}
    (correct : strategy.UnitCorrect ratio) (xs : List ℝ) (feasible : UnitFeasible m xs) :
    PackingRun (fun _ => ratio) (fun _ => []) xs (strategy.physicalBins xs) := by
  simpa only [List.nil_append, strategy.physicalBins_empty] using
    correct.physical_continuation [] xs (by simpa only [List.nil_append] using feasible)

theorem Strategy.UnitCorrect.physical_guarantees {m : ℕ} {ratio : ℝ} {strategy : Strategy m}
    (correct : strategy.UnitCorrect ratio) (xs : List ℝ) (feasible : UnitFeasible m xs) :
    (Starting.items (strategy.physicalBins xs)).Perm xs ∧
      (∀ b, (strategy.physicalBins xs b).sum ≤ ratio) ∧
      (∀ b x, x ∈ strategy.physicalBins xs b → 0 < x) := by
  have execution := correct.physical_execution xs feasible
  have empty : Starting.items (fun _ : Fin m => ([] : List ℝ)) = [] :=
    List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
  have conserved : (Starting.items (strategy.physicalBins xs)).Perm xs := by
    simpa only [empty, List.append_nil] using execution.items
  refine ⟨conserved, ?_, ?_⟩
  · intro b
    rw [strategy.physicalBins_load, Strategy.prefixLoad_eq_assignment]
    exact correct xs feasible b
  · intro b x member
    have packed : x ∈ Starting.items (strategy.physicalBins xs) :=
      List.mem_flatMap.mpr ⟨b, by simp, member⟩
    exact (feasible.item_bounds x (conserved.mem_iff.mp packed)).1

end BinStretching.OnlinePacking
