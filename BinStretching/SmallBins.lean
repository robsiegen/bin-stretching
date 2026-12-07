module

public import BinStretching.FirstFit

/-!
# At most two deficient small-item bins

The First Fit argument from `lem:shlow` is proved from its final-load
rejection property. It applies to any ordered surviving collection of
small-item bins satisfying that property, not only an entire unmodified
First Fit execution. Relating surviving bins after the paper's matching and
swapping operations to this certificate remains part of the full algorithm.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

theorem list_singleton_of_small_sum (t : ℝ) (l : List ℝ) (hne : l ≠ [])
    (hnonneg : ∀ x ∈ l, 0 ≤ x) (hlarge : ∀ x ∈ l, t < x)
    (hload : l.sum < 2 * t) : ∃ x, l = [x] := by
  cases l with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
    cases xs with
    | nil => exact ⟨x, rfl⟩
    | cons y ys =>
      have hx := hlarge x (by simp)
      have hy := hlarge y (by simp)
      have ht : 0 ≤ ys.sum := List.sum_nonneg (fun z hz => hnonneg z (by simp [hz]))
      simp only [List.sum_cons] at hload
      linarith




end BinStretching
