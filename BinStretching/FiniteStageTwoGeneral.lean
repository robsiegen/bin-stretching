module

public import BinStretching.FiniteStageTwoMargin

/-! # Finite Stage-2 exhaustion is impossible throughout the strict epsilon interval -/

@[expose] public section

namespace BinStretching

open FillUpPolicy

theorem stageTwo_perturbed_contradiction {ε y t β₀ : ℝ} (hε : Admissible ε)
    (strict : 0 < 2 - 60 * ε - 6 * ε ^ 2)
    (nonneg : 0 ≤ t) (small : 10000000 * t ≤ 2 - 60 * ε - 6 * ε ^ 2)
    (empty : 1 - 5 * ε ≤ (4 - 4 * ε) * y + 1007 * t)
    (weight : (18 - 2 * ε) * y ≤ betaTwo ε β₀ + 48 * t)
    (geometry : 4 - 4 * ε ≤ β₀ →
      β₀ * (1 - 5 / 2 * y) + (6 - 6 * ε) * y ≤ 3 + ε + 1007 * t) : False := by
  have betaUpper := (betaTwo_bounds (β₀ := β₀) hε).2
  have margin := stageTwoPolynomial_robust hε strict nonneg small empty (weight.trans (add_le_add betaUpper (le_refl (48 * t))))
  by_cases betaLower : 4 - 4 * ε ≤ β₀
  · have betaBound : betaTwo ε β₀ ≤ β₀ := max_le betaLower (min_le_left _ _)
    have coefficient : 0 ≤ 1 - 5 / 2 * y := by linarith [margin.2.2]
    have weighted := mul_le_mul_of_nonneg_right (weight.trans (add_le_add betaBound (le_refl (48 * t)))) coefficient
    have geometric := geometry betaLower
    have product := mul_nonneg nonneg margin.2.1
    have low := margin.1
    unfold stageTwoPolynomial at low
    nlinarith only [weighted, geometric, product, low, small, nonneg]
  · have betaBound : betaTwo ε β₀ ≤ 4 - 4 * ε :=
      max_le le_rfl ((min_le_left _ _).trans (le_of_not_ge betaLower))
    have scaledEmpty := mul_le_mul_of_nonneg_left empty (show 0 ≤ 18 - 2 * ε by linarith [hε.2])
    have scaledWeight := mul_le_mul_of_nonneg_left (weight.trans (add_le_add betaBound (le_refl (48 * t))))
      (show 0 ≤ 4 - 4 * ε by linarith [hε.2])
    have error := mul_nonneg nonneg (show 0 ≤ ε by linarith [hε.1])
    nlinarith only [scaledEmpty, scaledWeight, error, small, strict, nonneg]

theorem stageTwo_general_size_bound {ε : ℝ} (hε : Admissible ε)
    (strict : 0 < 2 - 60 * ε - 6 * ε ^ 2) (M e β₀ : ℝ) (mass : 0 < M)
    (large : 10000000 ≤ (2 - 60 * ε - 6 * ε ^ 2) * M)
    (empty : (1 - 5 * ε) * M ≤ (4 - 4 * ε) * e + 1007)
    (weight : (18 - 2 * ε) * e ≤ betaTwo ε β₀ * M + 48)
    (geometry : 4 - 4 * ε ≤ β₀ →
      β₀ * (M - 5 / 2 * e) + (6 - 6 * ε) * e ≤ (3 + ε) * M + 1007) : False := by
  apply stageTwo_perturbed_contradiction (y := e / M) (t := 1 / M) (β₀ := β₀) hε strict
  · positivity
  · rw [mul_one_div, div_le_iff₀ mass]
    exact large
  · have scaled := (div_le_div_iff_of_pos_right mass).mpr empty
    convert scaled using 1 <;> field_simp
  · have scaled := (div_le_div_iff_of_pos_right mass).mpr weight
    convert scaled using 1 <;> field_simp
  · intro lower
    have scaled := (div_le_div_iff_of_pos_right mass).mpr (geometry lower)
    convert scaled using 1 <;> field_simp

end BinStretching
