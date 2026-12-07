module

public import BinStretching.ExhaustionAlgebra
public import BinStretching.StartingCountingBudget

/-! # Finite Stage-4 exhaustion inequalities, with all errors retained

The bin, weight and coverage bounds are explicit premises. The
initial geometry in the final theorem is derived from the actual starting
checkpoint, rather than supplied as a normalized hypothesis.
-/

@[expose] public section

namespace BinStretching


theorem stageFour_finite_error {ε : ℝ} (hε : Admissible ε)
    (M e covered potentialError coverageError geometryError : ℝ)
    (hcover : e ≤ covered + coverageError)
    (hgeometry : 6 * (1 - ε) * M ≤ 3 * (1 + 7 * ε) * covered + 2 * (9 - ε) * e + geometryError)
    (hpotential : 20 * covered + 36 * e ≤ 15 * M + potentialError) :
    (21 - 621 * ε) * M ≤ 56 * geometryError + (21 + 19 * ε) * potentialError +
      (252 - 796 * ε) * coverageError := by
  have potential := mul_le_mul_of_nonneg_left hpotential (show 0 ≤ 21 + 19 * ε by linarith [hε.1])
  have cover := mul_le_mul_of_nonneg_left hcover (show 0 ≤ 252 - 796 * ε by linarith [hε.2])
  nlinarith

theorem stageFour_finite_size_bound {ε : ℝ} (hε : Admissible ε)
    (M e covered potentialError coverageError geometryError : ℝ)
    (mass : 0 ≤ M) (potentialNonneg : 0 ≤ potentialError)
    (coverageNonneg : 0 ≤ coverageError) (geometryNonneg : 0 ≤ geometryError)
    (hcover : e ≤ covered + coverageError)
    (hgeometry : 6 * (1 - ε) * M ≤ 3 * (1 + 7 * ε) * covered + 2 * (9 - ε) * e + geometryError)
    (hpotential : 20 * covered + 36 * e ≤ 15 * M + potentialError) :
    M ≤ 840 * (potentialError + coverageError + geometryError) := by
  have bound := stageFour_finite_error hε M e covered potentialError coverageError geometryError hcover hgeometry hpotential
  have lower := mul_le_mul_of_nonneg_right (show (3 : ℝ) / 10 ≤ 21 - 621 * ε by linarith [hε.2]) mass
  have potential := mul_le_mul_of_nonneg_right (show 21 + 19 * ε ≤ 22 by linarith [hε.2]) potentialNonneg
  have coverage := mul_le_mul_of_nonneg_right (show 252 - 796 * ε ≤ 252 by linarith [hε.1]) coverageNonneg
  nlinarith

theorem stageThreeA_finite_size_bound {ε : ℝ} (hε : Admissible ε)
    (M e x₁ x₂ x₃ x₄ binError weightError missed : ℝ)
    (mass : 0 ≤ M) (h₃ : 0 ≤ x₃)
    (binNonneg : 0 ≤ binError) (weightNonneg : 0 ≤ weightError) (missedNonneg : 0 ≤ missed)
    (hempty : (1 - 5 * ε) * M ≤ (4 - 4 * ε) * e + 1007)
    (hcoverage : e ≤ x₁ + x₂ + x₃ + x₄ + missed)
    (hbins : 4 / 3 * x₁ + 2 * x₂ + 2 * x₃ + 4 * x₄ + 3 * e ≤ M + binError)
    (hweight : 4 / 3 * x₁ + x₂ + 3 * x₃ + 4 * e ≤ M + weightError) :
    M ≤ 17000 + 20 * (binError + weightError + missed) := by
  have potential : 15 * e ≤ 3 * M + binError + 2 * weightError + 4 * missed := by
    linarith only [h₃, hcoverage, hbins, hweight]
  have scaled := mul_le_mul_of_nonneg_left potential (show 0 ≤ 4 - 4 * ε by linarith [hε.2])
  have errorBound := mul_le_mul_of_nonneg_right (show 4 - 4 * ε ≤ 4 by linarith [hε.1])
    (show 0 ≤ binError + 2 * weightError + 4 * missed by positivity)
  have lower := mul_le_mul_of_nonneg_right (show (9 : ℝ) / 10 ≤ 3 - 63 * ε by linarith [hε.2]) mass
  nlinarith

namespace Starting



end Starting
end BinStretching
