module

public import BinStretching.FirstFit

/-!
# First Fit with pre-existing loads

We run the existing First Fit model on the residual capacities `C - initial i`.
Thus list contents represent new items only; the reported final volume also
includes the initial loads. No sorting assumption is needed for `cor:FF11`.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

/-- Adjacent bins that both receive new items have combined final load
greater than `C` plus the initial load of the later bin. -/
theorem firstFit_preloaded_pair {m : ℕ} (C : ℝ) (initial : Fin m → ℝ)
    (bins : Fin m → List ℝ)
    (h : FirstFitReachable (fun i => C - initial i) bins)
    (i j : Fin m) (hij : i < j) (hne : bins j ≠ []) :
    C + initial j < (initial i + (bins i).sum) + (initial j + (bins j).sum) := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ bins j := by
    cases he : bins j with
    | nil => exact False.elim (hne he)
    | cons x xs => exact ⟨x, by simp⟩
  have hr := h.rejection i j hij x hx
  have hs : x ≤ (bins j).sum := List.single_le_sum (h.item_nonneg j) x hx
  linarith

/-- `cor:FF11` for `n+1` bins. This also covers the trivial one-bin case.
Every bin receives a new item, and every initial load is at least `p`. -/
theorem firstFit_preloaded_bound {n : ℕ} (C p : ℝ)
    (initial : Fin (n + 1) → ℝ) (bins : Fin (n + 1) → List ℝ)
    (hi : ∀ i, 0 ≤ initial i) (hp : ∀ i, p ≤ initial i)
    (h : FirstFitReachable (fun i => C - initial i) bins)
    (hne : ∀ i, bins i ≠ []) :
    (C + p) * (n : ℝ) / 2 ≤ ∑ i, (initial i + (bins i).sum) := by
  let final : Fin (n + 1) → ℝ := fun i => initial i + (bins i).sum
  have hnonneg : ∀ i, 0 ≤ final i := by
    intro i
    exact add_nonneg (hi i) (List.sum_nonneg (h.item_nonneg i))
  have hpair : ∀ i : Fin n, C + p ≤ final i.castSucc + final i.succ := by
    intro i
    have hr := firstFit_preloaded_pair C initial bins h i.castSucc i.succ
      (by simp) (hne i.succ)
    dsimp [final]
    linarith [hp i.succ]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hpair i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib] at hsum
  have hleft : (∑ i : Fin n, final i.castSucc) ≤ ∑ i, final i := by
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (hnonneg (Fin.last n))
  have hright : (∑ i : Fin n, final i.succ) ≤ ∑ i, final i := by
    rw [Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (hnonneg 0)
  change (C + p) * (n : ℝ) / 2 ≤ ∑ i, final i
  linarith

/-- The `9-ε` baseline used in the First Fit good situation. -/
theorem firstFit_preloaded_nine_bound {n : ℕ} (ε : ℝ)
    (initial : Fin (n + 1) → ℝ) (bins : Fin (n + 1) → List ℝ)
    (hi : ∀ i, 0 ≤ initial i)
    (h : FirstFitReachable (fun i => 18 - 2 * ε - initial i) bins)
    (hne : ∀ i, bins i ≠ []) :
    (9 - ε) * (n : ℝ) ≤ ∑ i, (initial i + (bins i).sum) := by
  have hb := firstFit_preloaded_bound (18 - 2 * ε) 0 initial bins hi hi h hne
  nlinarith

end BinStretching
