module

public import BinStretching.ExhaustionAlgebra

/-! # A uniform finite bound for the high-beta Stage-3 inequalities -/

@[expose] public section

namespace BinStretching

theorem stageThreeB_finite_size_bound {ε β : ℝ} (hε : Admissible ε)
    (lower : (9 - ε) / 2 ≤ β) (upper : β ≤ 6 - 6 * ε)
    (M e x : ℝ) (mass : 0 ≤ M) (low : 0 ≤ x)
    (geometry : 2 * (β - (3 + ε)) * M ≤
      (β - 3 + 11 * ε) * x + (4 * β - (9 - ε)) * e + 2014)
    (potential : 8 * β * x + 10 * (9 - ε) * e ≤ 6 * β * M + 1428) :
    M ≤ 272144 := by
  have nPositive : 0 < 9 - ε := by linarith [hε.2]
  have betaPositive : 0 < β := by linarith
  have dPositive : 0 ≤ 4 * β - (9 - ε) := by linarith
  have first := mul_nonneg nPositive.le
    (show 0 ≤ 4 * β - 5 * (β - 3 + 11 * ε) by linarith [hε.2])
  have second := mul_nonneg (show 0 ≤ 4 * β by linarith)
    (show 0 ≤ 4 * β - 2 * (9 - ε) by linarith)
  have coefficient : 0 ≤ 4 * β * (4 * β - (9 - ε)) - 5 * (9 - ε) * (β - 3 + 11 * ε) := by
    nlinarith only [first, second]
  have eliminated := mul_nonneg coefficient low
  have geometryPaid := mul_le_mul_of_nonneg_left geometry (show 0 ≤ 10 * (9 - ε) by linarith)
  have potentialPaid := mul_le_mul_of_nonneg_left potential dPositive
  have polynomial : (-24 * β ^ 2 + 26 * (9 - ε) * β - 20 * (9 - ε) * (3 + ε)) * M ≤
      10 * (9 - ε) * 2014 + (4 * β - (9 - ε)) * 1428 := by
    nlinarith only [geometryPaid, potentialPaid, eliminated]
  have margin := mul_le_mul_of_nonneg_right (stageThreeB_polynomial_margin hε lower upper).le mass
  have errorBound : 10 * (9 - ε) * 2014 + (4 * β - (9 - ε)) * 1428 ≤ 204108 := by
    linarith [hε.1]
  nlinarith only [polynomial, margin, errorBound]

end BinStretching
