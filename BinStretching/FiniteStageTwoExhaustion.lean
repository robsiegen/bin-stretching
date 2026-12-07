module

public import BinStretching.ExhaustionAlgebra
public import BinStretching.FillUpTypes

/-! # An explicit finite Stage-2 contradiction at epsilon one over thirty-three -/

@[expose] public section

namespace BinStretching

open FillUpPolicy

theorem stageTwo_one_over_33_size_bound (M e β₀ : ℝ) (mass : 1000000 ≤ M)
    (empty : (1 - 5 * (1 / 33 : ℝ)) * M ≤ (4 - 4 * (1 / 33 : ℝ)) * e + 1007)
    (weight : (18 - 2 * (1 / 33 : ℝ)) * e ≤ betaTwo (1 / 33) β₀ * M + 48)
    (geometry : 4 - 4 * (1 / 33 : ℝ) ≤ β₀ →
      β₀ * (M - 5 / 2 * e) + (6 - 6 * (1 / 33 : ℝ)) * e ≤ (3 + (1 / 33 : ℝ)) * M + 1007) : False := by
  have admissible := epsilon_one_over_33_strict.1
  have massPositive : 0 ≤ M := by linarith
  have betaUpper := (betaTwo_bounds (β₀ := β₀) admissible).2
  have weightUpper := mul_le_mul_of_nonneg_right betaUpper massPositive
  have low : (109 / 500 : ℝ) * M ≤ e := by norm_num at empty; linarith
  have high : e ≤ (251 / 1000 : ℝ) * M := by norm_num at weightUpper weight; linarith
  have coefficient : 0 ≤ M - 5 / 2 * e := by linarith
  by_cases betaLower : 4 - 4 * (1 / 33 : ℝ) ≤ β₀
  · have betaBound : betaTwo (1 / 33) β₀ ≤ β₀ := max_le betaLower (min_le_left _ _)
    have betaPaid := mul_le_mul_of_nonneg_right betaBound massPositive
    have geometric := mul_le_mul_of_nonneg_right (geometry betaLower) massPositive
    have weighted := mul_le_mul_of_nonneg_right (show (18 - 2 * (1 / 33 : ℝ)) * e ≤ β₀ * M + 48 by
      linarith) coefficient
    have positiveProduct := mul_nonneg massPositive (show 0 ≤ M - 1000000 by linarith)
    have increasing := mul_nonneg (sub_nonneg.mpr low)
      (show 0 ≤ (24 - 8 * (1 / 33 : ℝ)) * M -
        (45 - 5 * (1 / 33 : ℝ)) * (e + 109 / 500 * M) by linarith)
    nlinarith only [geometric, weighted, increasing, positiveProduct, low, mass]
  · have betaBound : betaTwo (1 / 33) β₀ ≤ 4 - 4 * (1 / 33 : ℝ) :=
      max_le le_rfl ((min_le_left _ _).trans (le_of_not_ge betaLower))
    have betaPaid := mul_le_mul_of_nonneg_right betaBound massPositive
    norm_num at empty weight betaPaid
    linarith

end BinStretching
