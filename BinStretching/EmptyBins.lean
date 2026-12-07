module

public import BinStretching.Weights

/-!
# Explicit empty-bin estimate at the transition

The volume calculation in `thm:emptywhensq>0` is formalized with explicit
lower and upper errors instead of `O(1)`. Establishing these errors from
the physical bin classes is not part of this file. The last theorem gives
a concrete linear lower bound once the error is small relative to `m`.
-/

@[expose] public section

namespace BinStretching




/-- The uniform estimate `e > m/32 - error/(4-4ε)`. It requires only
nonnegative numbers of regular, large-complete, and nice bins. -/
theorem empty_bins_linear_bound {ε : ℝ} (hε : Admissible ε)
    (m ℓ e n error : ℝ) (hℓ : 0 ≤ ℓ) (hregular : ℓ ≤ m) (hn : 0 ≤ n)
    (hvolume : (1 - 5 * ε) * (m - ℓ) + 4 * ε * ℓ + (2 + 8 * ε) * n - error <
      (4 - 4 * ε) * e) :
    m / 32 - error / (4 - 4 * ε) < e := by
  have hd : 0 < 4 - 4 * ε := by linarith [hε.2]
  have hfirst : (4 - 4 * ε) / 32 ≤ 1 - 5 * ε := by linarith [hε.2]
  have hsecond : (4 - 4 * ε) / 32 ≤ 4 * ε := by linarith [hε.1]
  have hfirstMul := mul_le_mul_of_nonneg_right hfirst (sub_nonneg.mpr hregular)
  have hsecondMul := mul_le_mul_of_nonneg_right hsecond hℓ
  have hnice : 0 ≤ (2 + 8 * ε) * n := mul_nonneg (by linarith [hε.1]) hn
  apply (mul_lt_mul_iff_left₀ hd).mp
  rw [sub_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith

/-- An explicit replacement for the asymptotic conclusion: whenever the
total error is at most `(4-4ε)m/64`, at least a `1/64` fraction is empty. -/
theorem empty_bins_positive_fraction {ε : ℝ} (hε : Admissible ε)
    (m ℓ e n error : ℝ) (hℓ : 0 ≤ ℓ) (hregular : ℓ ≤ m) (hn : 0 ≤ n)
    (hvolume : (1 - 5 * ε) * (m - ℓ) + 4 * ε * ℓ + (2 + 8 * ε) * n - error <
      (4 - 4 * ε) * e)
    (herror : error ≤ (4 - 4 * ε) * m / 64) : m / 64 < e := by
  have hb := empty_bins_linear_bound hε m ℓ e n error hℓ hregular hn hvolume
  have hd : 0 < 4 - 4 * ε := by linarith [hε.2]
  have he : error / (4 - 4 * ε) ≤ m / 64 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith
  linarith

end BinStretching
