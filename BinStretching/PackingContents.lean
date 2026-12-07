module

public import BinStretching.PackingIntervals
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-! # Physical contents persist and stay nonnegative -/

@[expose] public section

namespace BinStretching.CreditedPacking

theorem Run.bin_nonneg {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ xs s) : ∀ i x, x ∈ s.bins i → 0 ≤ x := by
  induction h with
  | empty => simp
  | @pack xs s previous b x hx hw hf ih =>
    intro i y hy
    change y ∈ Function.update s.bins b (x :: s.bins b) i at hy
    by_cases he : i = b
    · subst i
      rw [Function.update_self] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact ih b y hy
    · rw [Function.update_of_ne he] at hy
      exact ih i y hy

theorem Steps.contents_sublist {m : ℕ} {initial capacity : Fin m → ℝ} {s t : State m}
    (h : Steps initial capacity s t) : ∀ i, List.Sublist (s.bins i) (t.bins i) := by
  induction h with
  | refl => intro i; exact List.Sublist.refl _
  | @pack t previous b x hx hw hf ih =>
    intro i
    change List.Sublist (s.bins i) (Function.update t.bins b (x :: t.bins b) i)
    by_cases he : i = b
    · subst i
      rw [Function.update_self]
      exact (ih b).cons x
    · rw [Function.update_of_ne he]
      exact ih i


end BinStretching.CreditedPacking
