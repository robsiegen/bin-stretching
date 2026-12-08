module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.SplitIfs

/-!
# Finite packings and volume bounds

The paper scales the offline bin capacity to 12. Items have distinct indices,
so equal-sized items are counted separately. A packing assigns each item to
exactly one of `m` bins. No online algorithm is assumed in this file.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

/-- Sum an additive quantity over the item indices assigned to bin `b`.
For physical load the quantity is the item size; other lemmas use weights.
`a : ι → Fin m` assigns each item to exactly one of the `m` named bins.
Unused bins are allowed. Distinct indices remain distinct even at equal size. -/
def binSum {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    {m : ℕ} (a : ι → Fin m) (f : ι → M) (b : Fin m) : M :=
  ∑ i, if a i = b then f i else 0

/-- Assigning every item once preserves every additive quantity. -/
theorem sum_binSum {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    {m : ℕ} (a : ι → Fin m) (f : ι → M) :
    ∑ b, binSum a f b = ∑ i, f i := by
  classical
  simp only [binSum]
  rw [Finset.sum_comm]
  simp

/-- The offline promise, in the proof's scale where bin capacity is 12.
Every item has a strictly positive real size, and there EXISTS an assignment of
all items to at most `m` bins, each of load at most 12. The witness assignment
may use the complete input. It is not supplied as advice to the online rule.
The total-volume bound is a consequence of this packing promise, not its
definition. -/
def Feasible {ι : Type*} [Fintype ι] (m : ℕ) (s : ι → ℝ) : Prop :=
  (∀ i, 0 < s i) ∧ ∃ a : ι → Fin m, ∀ b, binSum a s b ≤ 12

/-- The volume bound `s(I) ≤ 12m` follows from offline feasibility. -/
theorem Feasible.total_size_le {ι : Type*} [Fintype ι] {m : ℕ} {s : ι → ℝ}
    (h : Feasible m s) : ∑ i, s i ≤ 12 * (m : ℝ) := by
  obtain ⟨_, a, ha⟩ := h
  rw [← sum_binSum a s]
  calc
    ∑ b, binSum a s b ≤ ∑ _b : Fin m, (12 : ℝ) := Finset.sum_le_sum fun b _ => ha b
    _ = 12 * (m : ℝ) := by simp; ring

/-- The individual size bound is a consequence of an actual packing. -/
theorem Feasible.item_le_twelve {ι : Type*} [Fintype ι] {m : ℕ} {s : ι → ℝ}
    (h : Feasible m s) (i : ι) : s i ≤ 12 := by
  classical
  obtain ⟨hs, a, ha⟩ := h
  have hsingle : s i ≤ binSum a s (a i) := by
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι),
        0 ≤ (if a j = a i then s j else 0) := by
      intro j _
      split_ifs
      · exact (hs j).le
      · exact le_rfl
    simpa [binSum] using Finset.single_le_sum hnonneg (Finset.mem_univ i)
  exact hsingle.trans (ha (a i))

end BinStretching
