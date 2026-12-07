module

public import BinStretching.Weights

/-!
# Volume accounting at the transition to fill-up

The quantities counted and ignored are real volumes, so they can include
parts of items after virtual reassignment. The bounds for future items
still use distinct indices in a feasible offline input.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

/-- A baseline lower bound with an explicitly bounded set of exceptions. -/
theorem sum_with_exceptions {r : ℕ} (load : Fin r → ℝ)
    (baseline deficit : ℝ) (hd : 0 ≤ deficit) (exceptions : Finset (Fin r))
    (limit : ℕ) (hcard : exceptions.card ≤ limit)
    (hlow : ∀ i, baseline - deficit ≤ load i)
    (hregular : ∀ i, i ∉ exceptions → baseline ≤ load i) :
    baseline * (r : ℝ) - (limit : ℝ) * deficit ≤ ∑ i, load i := by
  classical
  have hp : ∀ i, baseline - (if i ∈ exceptions then deficit else 0) ≤ load i := by
    intro i
    by_cases hi : i ∈ exceptions
    · simpa [hi] using hlow i
    · simpa [hi] using hregular i hi
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) => hp i)
  have hcast : (exceptions.card : ℝ) ≤ (limit : ℝ) := by exact_mod_cast hcard
  have hm := mul_le_mul_of_nonneg_right hcast hd
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  have he : (∑ i : Fin r, if i ∈ exceptions then deficit else 0) =
      (exceptions.card : ℝ) * deficit := by simp
  rw [he] at hs
  linarith

/-- The two exceptional bins in `thm:ffcase` lose at most `2(1+7ε)`
from a baseline of `9-ε` per ignored bin. -/
theorem ignored_bins_bound {r : ℕ} {ε : ℝ} (hε : Admissible ε)
    (load : Fin r → ℝ) (hlow : ∀ i, 8 - 8 * ε < load i)
    (hcard : (Finset.univ.filter (fun i => load i ≤ 9 - ε)).card ≤ 2) :
    (9 - ε) * (r : ℝ) - 2 * (1 + 7 * ε) ≤ ∑ i, load i := by
  classical
  apply sum_with_exceptions load (9 - ε) (1 + 7 * ε)
    (by linarith [hε.1]) (Finset.univ.filter (fun i => load i ≤ 9 - ε)) 2 hcard
  · intro i
    linarith [hlow i]
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    exact hi.le

/-- The main displayed inequality of `thm:finalphaseworks`. `Φ` is the
offline budget minus arrived volume, and arrived = counted + ignored. -/
theorem fillUp_foundation (ε m c q1big k counted ignored Φ : ℝ)
    (haccount : Φ + counted + ignored = 12 * m)
    (hcounted : (3 + ε) * m + (c + q1big + k) * (9 - ε) ≤ counted) :
    Φ + ignored ≤ (m - c - q1big - k) * (9 - ε) := by
  nlinarith





end BinStretching
