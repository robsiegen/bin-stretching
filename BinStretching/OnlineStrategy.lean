module

public import BinStretching.ListInput

/-! # Causal strategies and consistent families of finite input assignments

A strategy sees only earlier item sizes and the current item. The equivalence
below makes uniformity explicit: completed packings for separate inputs
describe an online algorithm only if their assignments agree under extension.
-/

@[expose] public section

namespace BinStretching.OnlinePacking

/-- A deterministic online rule. Its first argument is the entire observed
history, in arrival order; its second is the current item's size. Its answer
is one of the fixed `m` bins. There is no argument for the unseen suffix,
the final input length, or a full-input offline packing. In the main theorem
the rule may depend on the fixed parameters `m` and ε, and is chosen before
the input. This is a mathematical function; no running-time claim is made. -/
abbrev Strategy (m : ℕ) := List ℝ → ℝ → Fin m
/-- One complete item-to-bin assignment for each finite list.
Such a family is not automatically online: `PrefixConsistent` expresses
the agreement between different extensions that an online rule requires. -/
abbrev AssignmentFamily (m : ℕ) := (xs : List ℝ) → Fin xs.length → Fin m

/-- The assignment induced by a single online rule. Item position `i`
is sent to the bin chosen from `xs.take i.val` and `xs.get i`, so the rule
sees precisely the earlier items and the current item. Later extensions
cannot change this assignment. -/
def Strategy.assignment {m : ℕ} (strategy : Strategy m) : AssignmentFamily m :=
  fun xs i => strategy (xs.take i.val) (xs.get i)

/-- Extending the input preserves the named bin of every earlier item
position. This rules out repacking earlier items after seeing a suffix,
including when several items have the same size. -/
def PrefixConsistent {m : ℕ} (family : AssignmentFamily m) : Prop :=
  ∀ (xs suffix : List ℝ) (i : Fin xs.length),
    family (xs ++ suffix) ⟨i.val, by simp only [List.length_append]; omega⟩ = family xs i

/-- For EVERY finite input satisfying the offline capacity-12 promise,
EVERY algorithm bin has load at most `capacity`. The offline assignment in
the promise and the algorithm's assignment are allowed to be different. -/
def CapacityBound {m : ℕ} (capacity : ℝ) (family : AssignmentFamily m) : Prop :=
  ∀ xs : List ℝ, ListFeasible m xs → ∀ b, binSum (family xs) xs.get b ≤ capacity

/-- The capacity guarantee for the assignments induced by this one
fixed strategy. The guarantee is restricted to feasible inputs; the rule
itself is a total function on all histories and real arrivals. -/
def Strategy.Correct {m : ℕ} (capacity : ℝ) (strategy : Strategy m) : Prop :=
  CapacityBound capacity strategy.assignment

def familyStrategy {m : ℕ} (family : AssignmentFamily m) : Strategy m :=
  fun history x => family (history ++ [x]) ⟨history.length, by simp⟩

theorem Strategy.assignment_prefix_consistent {m : ℕ} (strategy : Strategy m) :
    PrefixConsistent strategy.assignment := by
  intro xs suffix i
  simp only [Strategy.assignment, List.get_eq_getElem,
    List.getElem_append_left i.isLt, List.take_append_of_le_length i.isLt.le]

theorem AssignmentFamily.congr_input {m : ℕ} (family : AssignmentFamily m)
    {xs ys : List ℝ} (same : xs = ys) (i : Fin xs.length) (j : Fin ys.length)
    (index : i.val = j.val) : family xs i = family ys j := by
  subst ys
  have equal : i = j := Fin.ext index
  rw [equal]

theorem familyStrategy_assignment {m : ℕ} (family : AssignmentFamily m)
    (consistent : PrefixConsistent family) : (familyStrategy family).assignment = family := by
  funext xs i
  have beforeLength : (xs.take i.val).length = i.val := by simp
  have split : (xs.take i.val ++ [xs.get i]) ++ xs.drop (i.val + 1) = xs := by
    rw [List.get_eq_getElem, List.take_append_getElem i.isLt, List.take_append_drop]
  have agreed := consistent (xs.take i.val ++ [xs.get i]) (xs.drop (i.val + 1))
    ⟨(xs.take i.val).length, by simp⟩
  exact agreed.symm.trans (family.congr_input split _ i beforeLength)

theorem exists_strategy_iff_consistent_assignments {m : ℕ} (capacity : ℝ) :
    (∃ strategy : Strategy m, strategy.Correct capacity) ↔
      ∃ family : AssignmentFamily m, PrefixConsistent family ∧ CapacityBound capacity family := by
  constructor
  · rintro ⟨strategy, correct⟩
    exact ⟨strategy.assignment, strategy.assignment_prefix_consistent, correct⟩
  · rintro ⟨family, consistent, bounded⟩
    refine ⟨familyStrategy family, ?_⟩
    unfold Strategy.Correct
    rw [familyStrategy_assignment family consistent]
    exact bounded

/-- The unscaled asymptotic guarantee. For fixed ε there is a threshold
`N`; for every `m ≥ N` there is one online strategy that works for every
feasible finite input. The threshold may depend on ε, and the strategy may
depend on ε and `m`, but neither is chosen after seeing the input. -/
def EventuallyOnline (ε : ℝ) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ strategy : Strategy m, strategy.Correct (18 - 2 * ε)

theorem eventuallyOnline_iff_consistent_assignments (ε : ℝ) :
    EventuallyOnline ε ↔ ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ family : AssignmentFamily m, PrefixConsistent family ∧ CapacityBound (18 - 2 * ε) family := by
  constructor
  · rintro ⟨N, strategies⟩
    exact ⟨N, fun m large => (exists_strategy_iff_consistent_assignments _).mp (strategies m large)⟩
  · rintro ⟨N, families⟩
    exact ⟨N, fun m large => (exists_strategy_iff_consistent_assignments _).mpr (families m large)⟩

end BinStretching.OnlinePacking
