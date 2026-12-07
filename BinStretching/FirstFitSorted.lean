module

public import BinStretching.FirstFit

/-!
# First Fit on bins sorted by capacity

The numerical induction groups bins into blocks of `k+1`, leaving a
possibly shorter first block. It is separate from the operational First
Fit argument so the summation bookkeeping is reusable.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

/-- Sum the block guarantees for nondecreasing capacities. This is the
counting argument in `lem:FFvarbin`, with denominators cleared. -/
theorem ordered_block_estimate (k v : ℕ) (capacity load : ℕ → ℝ) :
    (∀ i, i < v → 0 ≤ load i) →
    (∀ i j, i ≤ j → j < v → capacity i ≤ capacity j) →
    (∀ a r, r ≤ k → a + r + 1 ≤ v →
      (∑ i ∈ Finset.range r, capacity (a + i)) ≤
        ∑ i ∈ Finset.range (r + 1), load (a + i)) →
    (k : ℝ) * (∑ i ∈ Finset.range (v - 1), capacity i) ≤
      ((k : ℝ) + 1) * (∑ i ∈ Finset.range v, load i) := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro hl hmono hb
    by_cases hz : v = 0
    · subst v
      simp
    have hv : 0 < v := Nat.pos_of_ne_zero hz
    have hls : 0 ≤ ∑ i ∈ Finset.range v, load i :=
      Finset.sum_nonneg fun i hi => hl i (Finset.mem_range.mp hi)
    by_cases hshort : v ≤ k + 1
    · have h := hb 0 (v - 1) (by omega) (by omega)
      have he : v - 1 + 1 = v := by omega
      simp only [zero_add, he] at h
      have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      nlinarith
    · let n := v - (k + 1)
      have hn : 0 < n := by dsimp [n]; omega
      have hnv : n < v := by dsimp [n]; omega
      have hvsplit : v = n + (k + 1) := by dsimp [n]; omega
      have hvs : v - 1 = n + k := by omega
      have hns : n = (n - 1) + 1 := by omega
      have hi := ih n hnv
        (fun i hi => hl i (by omega))
        (fun i j hij hj => hmono i j hij (by omega))
        (fun a r hr har => hb a r hr (by omega))
      have hlast := hb n k (le_refl k) (by omega)
      have hmonoSum : (k : ℝ) * capacity (n - 1) ≤
          ∑ i ∈ Finset.range k, capacity (n + i) := by
        calc
          (k : ℝ) * capacity (n - 1) =
              ∑ _i ∈ Finset.range k, capacity (n - 1) := by simp
          _ ≤ ∑ i ∈ Finset.range k, capacity (n + i) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' := Finset.mem_range.mp hi
            exact hmono (n - 1) (n + i) (by omega) (by omega)
      have hcapSplit : (∑ i ∈ Finset.range (v - 1), capacity i) =
          (∑ i ∈ Finset.range (n - 1), capacity i) + capacity (n - 1) +
            ∑ i ∈ Finset.range k, capacity (n + i) := by
        rw [hvs, Finset.sum_range_add]
        conv_lhs => arg 1; rw [hns, Finset.sum_range_succ]
      have hloadSplit : (∑ i ∈ Finset.range v, load i) =
          (∑ i ∈ Finset.range n, load i) +
            ∑ i ∈ Finset.range (k + 1), load (n + i) := by
        rw [hvsplit, Finset.sum_range_add]
      have hlastMul := mul_le_mul_of_nonneg_left hlast
        (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
      rw [hcapSplit, hloadSplit]
      nlinarith





end BinStretching
