module

public import BinStretching.FirstFitContinuation

/-! # First Fit choices and prefix states are determined by the observed input -/

@[expose] public section

namespace BinStretching

theorem first_fit_bin_unique {v : ℕ} (capacity : Fin v → ℝ) (bins : Fin v → List ℝ)
    (x : ℝ) (i j : Fin v) (fitsI : (bins i).sum + x ≤ capacity i)
    (firstI : ∀ k, k < i → capacity k < (bins k).sum + x)
    (fitsJ : (bins j).sum + x ≤ capacity j)
    (firstJ : ∀ k, k < j → capacity k < (bins k).sum + x) : i = j := by
  rcases lt_trichotomy i j with before | same | after
  · exact False.elim (not_lt_of_ge fitsI (firstJ i before))
  · exact same
  · exact False.elim (not_lt_of_ge fitsJ (firstI j after))

theorem FirstFitRun.unique {v : ℕ} {capacity : Fin v → ℝ}
    {bins first second : Fin v → List ℝ} {xs : List ℝ}
    (left : FirstFitRun capacity bins xs first) (right : FirstFitRun capacity bins xs second) : first = second := by
  induction left generalizing second with
  | nil => cases right; rfl
  | @cons bins first xs j x nonneg fits earlier rest ih =>
    cases right with
    | cons k _ otherNonneg otherFits otherEarlier otherRest =>
      have same := first_fit_bin_unique capacity bins x j k fits earlier otherFits otherEarlier
      subst k
      exact ih otherRest

theorem FirstFitRun.split {v : ℕ} {capacity : Fin v → ℝ}
    {bins final : Fin v → List ℝ} (xs ys : List ℝ)
    (run : FirstFitRun capacity bins (xs ++ ys) final) :
    ∃ middle, FirstFitRun capacity bins xs middle ∧ FirstFitRun capacity middle ys final := by
  induction xs generalizing bins with
  | nil => exact ⟨bins, .nil _, by simpa using run⟩
  | cons x xs ih =>
    cases run with
    | cons j _ nonneg fits first rest =>
      obtain ⟨middle, left, right⟩ := ih rest
      exact ⟨middle, .cons j x nonneg fits first left, right⟩

theorem FirstFitRun.prefix_continuation {v : ℕ} {capacity : Fin v → ℝ}
    {bins middle final : Fin v → List ℝ} {xs ys : List ℝ}
    (before : FirstFitRun capacity bins xs middle)
    (extended : FirstFitRun capacity bins (xs ++ ys) final) : FirstFitRun capacity middle ys final := by
  obtain ⟨other, shared, later⟩ := extended.split xs ys
  have same := before.unique shared
  simpa only [same] using later

end BinStretching
