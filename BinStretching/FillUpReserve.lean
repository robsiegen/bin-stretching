module

public import BinStretching.VolumeAccounting
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Reserve inequalities for the fill-up rules

The arithmetic core of `thm:rule1` is stated using the actual floor and
ceiling in the promotion rule. The normalized quantities `credit` and
`remaining` are `V/(10+6ε)` and `(Φ+ignored)/(10+6ε)` respectively.
Bin counts are real-valued here to keep the arithmetic independent of
the future finite-set state model; nonnegativity and all conservation
identities needed by the proof are explicit hypotheses.
-/

@[expose] public section

namespace BinStretching

/-- The strict ratio bounds used throughout the reserve argument. -/
theorem fillUp_ratio_bounds {ε : ℝ} (hε : Admissible ε) :
    (7 : ℝ) / 8 < (9 - ε) / (10 + 6 * ε) ∧
      (9 - ε) / (10 + 6 * ε) < 1 := by
  have ht : 0 < 10 + 6 * ε := by linarith [hε.1]
  constructor
  · apply (lt_div_iff₀ ht).mpr
    linarith [hε.2]
  · apply (div_lt_iff₀ ht).mpr
    linarith [hε.1]



/-- The initial ceiling-sized set of special bins leaves more than 63
bins outside it. -/
theorem fillUp_initial_reserve (ratio u0 : ℝ)
    (hr : (7 : ℝ) / 8 < ratio) (hu : 96 ≤ u0) :
    (⌈(1 - ratio) * u0⌉ : ℝ) + 20 < u0 - 63 := by
  have hc := Int.ceil_lt_add_one ((1 - ratio) * u0)
  nlinarith

/-- A requested promotion update leaves over 63 unused bins outside
the special set, even after reaching its floor-defined target. -/
theorem fillUp_promotion_reserve (ratio u0 u zD zOther δ credit remaining : ℝ)
    (hr : (7 : ℝ) / 8 < ratio) (hδ : δ ≤ 4)
    (hcount : u0 = u + zD + zOther) (hp : 0 ≤ remaining)
    (hbudget : remaining ≤ ratio * (u0 - 100 + δ) - credit) :
    (⌈(1 - ratio) * u0⌉ : ℝ) + 20 - zD + (⌊credit - zOther⌋ : ℝ) < u - 63 := by
  have hc := Int.ceil_lt_add_one ((1 - ratio) * u0)
  have hf := Int.floor_le (credit - zOther)
  have hδr : ratio * δ ≤ ratio * 4 := mul_le_mul_of_nonneg_left hδ (by linarith)
  have he : ratio * u0 = ratio * u + ratio * zD + ratio * zOther := by rw [hcount]; ring
  nlinarith

/-- The quantitative core of `thm:rule1` after the promotion update:
`d>15`, `u-d>57`, and the stronger remaining-volume estimate used for
the top-threat bound. This includes the case where no promotion is needed. -/
theorem fillUp_reserves (ratio u0 u zD zOther p d δ credit remaining : ℝ)
    (hr : (7 : ℝ) / 8 < ratio ∧ ratio < 1) (hu : 0 ≤ u) (hδ : δ ≤ 4)
    (hcount : u0 = u + zD + zOther)
    (hd : d = (⌈(1 - ratio) * u0⌉ : ℝ) + 20 - zD + p)
    (hp : 0 ≤ remaining)
    (hbudget : remaining ≤ ratio * (u0 - 100 + δ) - credit)
    (h1 : ratio * (zD + zOther - 4) ≤ credit)
    (h2 : zOther + p - 6 ≤ credit)
    (h3 : (⌊credit - zOther⌋ : ℝ) ≤ p) :
    15 < d ∧ 57 < u - d ∧ remaining < u - d - 57 ∧
      remaining ≤ ratio * (u - 92) := by
  have hcLower := Int.le_ceil ((1 - ratio) * u0)
  have hcUpper := Int.ceil_lt_add_one ((1 - ratio) * u0)
  have hf := Int.lt_floor_add_one (credit - zOther)
  have hδr : ratio * δ ≤ ratio * 4 := mul_le_mul_of_nonneg_left hδ (by linarith [hr.1])
  have he : ratio * u0 = ratio * u + ratio * zD + ratio * zOther := by rw [hcount]; ring
  have hdLower : 15 < d := by nlinarith [hr.1, hr.2]
  have htop : remaining < u - d - 57 := by nlinarith [hr.1]
  have hbig : remaining ≤ ratio * (u - 92) := by nlinarith
  exact ⟨hdLower, by linarith, htop, hbig⟩

end BinStretching
