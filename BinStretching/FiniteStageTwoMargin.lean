module

public import BinStretching.ExhaustionAlgebra
public import BinStretching.FillUpTypes

/-! # A positive Stage-2 margin survives a uniform finite perturbation -/

@[expose] public section

namespace BinStretching

theorem stageTwoPolynomial_perturbation {ε x d : ℝ} (hε : Admissible ε)
    (hx : 0 ≤ x) (upper : x ≤ 1) (hd : 0 ≤ d) (small : d ≤ 1) :
    stageTwoPolynomial ε x - 200 * d ≤ stageTwoPolynomial ε (x - d) ∧
      stageTwoPolynomial ε x - 200 * d ≤ stageTwoPolynomial ε (x + d) := by
  have coeff : 0 ≤ 45 - 5 * ε := by linarith [hε.2]
  have xprod := mul_nonneg (mul_nonneg coeff hd) hx
  have dprod := mul_nonneg (mul_nonneg coeff hd) (sub_nonneg.mpr small)
  have epsprod := mul_nonneg (show 0 ≤ ε by linarith [hε.1]) hd
  have ceiling := mul_nonneg (mul_nonneg coeff hd) (sub_nonneg.mpr upper)
  constructor <;> unfold stageTwoPolynomial <;> nlinarith only [xprod, dprod, epsprod, ceiling, hd]

set_option maxHeartbeats 800000 in
theorem stageTwoPolynomial_robust {ε y t : ℝ} (hε : Admissible ε)
    (strict : 0 < 2 - 60 * ε - 6 * ε ^ 2)
    (nonneg : 0 ≤ t) (small : 10000000 * t ≤ 2 - 60 * ε - 6 * ε ^ 2)
    (low : 1 - 5 * ε ≤ (4 - 4 * ε) * y + 1007 * t)
    (high : (18 - 2 * ε) * y ≤ (9 - ε) / 2 + 48 * t) :
    (2 - 60 * ε - 6 * ε ^ 2) / 16 < stageTwoPolynomial ε y ∧ 0 ≤ y ∧ y ≤ 3 / 10 := by
  let g := 2 - 60 * ε - 6 * ε ^ 2
  let d := g / 10000
  let a := (1 - 5 * ε) / (4 - 4 * ε)
  have gp : 0 < g := strict
  have gu : g ≤ 1 := by dsimp [g]; nlinarith only [hε.1, sq_nonneg ε]
  have dp : 0 ≤ d := by dsimp [d]; positivity
  have du : d ≤ 1 / 10000 := by dsimp [d]; linarith
  have ff : 0 < 4 - 4 * ε := by linarith [hε.2]
  have aid : a * (4 - 4 * ε) = 1 - 5 * ε := div_mul_cancel₀ _ ff.ne'
  have au : a ≤ 1 / 4 := (div_le_iff₀ ff).mpr (by linarith [hε.1])
  have al : 1 / 5 ≤ a := (le_div_iff₀ ff).mpr (by linarith [hε.2])
  have scale : 10000000 * t ≤ 10000 * d := by dsimp [d, g]; linarith
  have ffδ := mul_nonneg (show 0 ≤ (4 - 4 * ε) - 3 by linarith [hε.2]) dp
  have onδ := mul_nonneg (show 0 ≤ (18 - 2 * ε) - 17 by linarith [hε.2]) dp
  have lower : a - d ≤ y := by nlinarith only [low, aid, ffδ, scale, ff, nonneg]
  have upper : y ≤ 1 / 4 + d := by nlinarith only [high, onδ, scale, nonneg, show 0 < 18 - 2 * ε by linarith [hε.2]]
  have left := (stageTwoPolynomial_perturbation hε (by linarith : 0 ≤ a) (by linarith : a ≤ 1) dp (by linarith)).1
  have leftMargin := stageTwoPolynomial_left_margin hε strict
  have leftPos : g / 16 < stageTwoPolynomial ε (a - d) := by
    change 3 / 32 * g ≤ stageTwoPolynomial ε a at leftMargin
    dsimp only [d] at left
    linarith only [left, leftMargin, gp]
  exact ⟨leftPos.trans_le (stageTwoPolynomial_mono hε lower (by linarith only [upper, du])),
    by linarith only [lower, al, du], by linarith only [upper, du]⟩

end BinStretching
