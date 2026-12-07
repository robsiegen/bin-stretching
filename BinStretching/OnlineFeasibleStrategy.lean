module

public import BinStretching.OnlineStrategy

/-! # Causal strategies from assignments consistent on feasible inputs

The capacity specification only concerns offline-feasible input lists. Hence
the family-to-strategy bridge needs agreement only when the longer input is
feasible. Values on impossible inputs may be chosen arbitrarily.
-/

@[expose] public section

namespace BinStretching.OnlinePacking

def PrefixConsistentOnFeasible {m : ℕ} (family : AssignmentFamily m) : Prop :=
  ∀ (xs suffix : List ℝ), ListFeasible m (xs ++ suffix) →
    ∀ (i : Fin xs.length),
      family (xs ++ suffix) ⟨i.val, by simp only [List.length_append]; omega⟩ = family xs i

theorem PrefixConsistent.on_feasible {m : ℕ} {family : AssignmentFamily m}
    (consistent : PrefixConsistent family) : PrefixConsistentOnFeasible family := by
  intro xs suffix _ i
  exact consistent xs suffix i

theorem familyStrategy_assignment_on_feasible {m : ℕ} (family : AssignmentFamily m)
    (consistent : PrefixConsistentOnFeasible family)
    {xs : List ℝ} (feasible : ListFeasible m xs) :
    (familyStrategy family).assignment xs = family xs := by
  funext i
  have beforeLength : (xs.take i.val).length = i.val := by simp
  have split : (xs.take i.val ++ [xs.get i]) ++ xs.drop (i.val + 1) = xs := by
    rw [List.get_eq_getElem, List.take_append_getElem i.isLt, List.take_append_drop]
  have agreed := consistent (xs.take i.val ++ [xs.get i]) (xs.drop (i.val + 1))
    (by simpa only [split] using feasible)
    ⟨(xs.take i.val).length, by simp⟩
  exact agreed.symm.trans (family.congr_input split _ i beforeLength)

theorem familyStrategy_correct_on_feasible {m : ℕ} {family : AssignmentFamily m}
    {capacity : ℝ} (consistent : PrefixConsistentOnFeasible family)
    (bounded : CapacityBound capacity family) :
    (familyStrategy family).Correct capacity := by
  intro xs feasible b
  rw [familyStrategy_assignment_on_feasible family consistent feasible]
  exact bounded xs feasible b

theorem exists_strategy_iff_feasible_consistent_assignments {m : ℕ} (capacity : ℝ) :
    (∃ strategy : Strategy m, strategy.Correct capacity) ↔
      ∃ family : AssignmentFamily m,
        PrefixConsistentOnFeasible family ∧ CapacityBound capacity family := by
  constructor
  · rintro ⟨strategy, correct⟩
    exact ⟨strategy.assignment, strategy.assignment_prefix_consistent.on_feasible, correct⟩
  · rintro ⟨family, consistent, bounded⟩
    exact ⟨familyStrategy family, familyStrategy_correct_on_feasible consistent bounded⟩

theorem eventuallyOnline_iff_feasible_consistent_assignments (ε : ℝ) :
    EventuallyOnline ε ↔ ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ family : AssignmentFamily m, PrefixConsistentOnFeasible family ∧
        CapacityBound (18 - 2 * ε) family := by
  constructor
  · rintro ⟨N, strategies⟩
    exact ⟨N, fun m large =>
      (exists_strategy_iff_feasible_consistent_assignments _).mp (strategies m large)⟩
  · rintro ⟨N, families⟩
    exact ⟨N, fun m large =>
      (exists_strategy_iff_feasible_consistent_assignments _).mpr (families m large)⟩

end BinStretching.OnlinePacking
