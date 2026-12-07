module

public import BinStretching.FirstFitSorted

/-!
# Fill-up quotas and completed-group volume

These are local guarantees for the item ranges in `filluprules.tex` and
the groups in `secondphase.tex`. The stage controller bounds the number
of incomplete groups when applying these local estimates.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

theorem finite_sum_le {k : ℕ} (x : Fin k → ℝ) (upper : ℝ)
    (hx : ∀ i, x i ≤ upper) : (∑ i, x i) ≤ (k : ℝ) * upper := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hx i))

theorem finite_sum_ge {k : ℕ} (x : Fin k → ℝ) (lower : ℝ)
    (hx : ∀ i, lower ≤ x i) : (k : ℝ) * lower ≤ ∑ i, x i := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hx i))













end BinStretching
