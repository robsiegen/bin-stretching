module

public import BinStretching.FirstFitSorted
public import BinStretching.FillUpQuotas

/-!
# First Fit contributions at every fill-up prefix

Item-count guarantees are derived from actual First Fit rejections and
the size thresholds. The open last bin need not meet a completed quota.
Released initial volume is included once as a separate nonnegative term.
The controller supplies bin selection/order and identifies removed bins
with these prefixes.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

theorem list_sum_le_length_mul (xs : List ℝ) (upper : ℝ)
    (hx : ∀ x ∈ xs, x ≤ upper) : xs.sum ≤ (xs.length : ℝ) * upper := by
  have hs := finite_sum_le (fun i : Fin xs.length => xs.get i) upper
    (fun i => hx _ (List.get_mem _ _))
  simpa only [← List.sum_ofFn, List.ofFn_get] using hs

/-- A partial quarter-minus group pays for each of its at most three
removed special bins as soon as the first item in the next bin is placed. -/
theorem quarterMinus_incomplete_prefix {k : ℕ} (hk : k ≤ 3)
    {ε : ℝ} (hε : Admissible ε) (capacity load released : Fin k → ℝ)
    (x : ℝ) (hx₀ : 0 ≤ x) (hx : x ≤ (9 - ε) / 2)
    (hbase : ∀ i, 12 + 4 * ε ≤ capacity i + released i)
    (hreject : ∀ i, capacity i < load i + x) :
    (9 - ε) * (k : ℝ) ≤ (∑ i, load i) + (∑ i, released i) + x := by
  have hb : ∀ i, 12 + 4 * ε ≤ load i + released i + x := by
    intro i
    linarith [hbase i, hreject i]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hb i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
    exact hx₀
  all_goals norm_num only [Nat.cast_ofNat] at hs ⊢
  all_goals linarith [hε.1]

end BinStretching
