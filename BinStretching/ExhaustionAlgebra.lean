module

public import BinStretching.EmptyBins
public import Mathlib.Tactic.FieldSimp

/-!
# Algebra excluding normalized exhaustion configurations

These are the final inequalities in `finish.tex`. Bin-count, weight,
coverage, and initial-geometry inequalities are explicit premises here.
Their derivation from physical executions and the limiting-subsequence
argument are not asserted by these algebraic contradictions.
-/

@[expose] public section

namespace BinStretching





/-- The upper beta endpoint gives a uniform lower bound throughout the interval. -/
theorem stageThreeB_polynomial_lower {ε β : ℝ} (hε : Admissible ε)
    (hβlo : (9 - ε) / 2 ≤ β) (hβhi : β ≤ 6 - 6 * ε) :
    16 * ε * (3 - 43 * ε) ≤
      -24 * β ^ 2 + 26 * (9 - ε) * β - 20 * (9 - ε) * (3 + ε) := by
  have remainder := mul_nonneg (sub_nonneg.mpr hβhi)
    (show 0 ≤ 24 * β - 90 - 118 * ε by linarith [hε.2])
  nlinarith only [remainder]

/-- A shared positive margin for the normalized and finite Stage-3B arguments. -/
theorem stageThreeB_polynomial_margin {ε β : ℝ} (hε : Admissible ε)
    (lower : (9 - ε) / 2 ≤ β) (upper : β ≤ 6 - 6 * ε) :
    3 / 4 < -24 * β ^ 2 + 26 * (9 - ε) * β - 20 * (9 - ε) * (3 + ε) := by
  have right := mul_le_mul (show (16 / 33 : ℝ) ≤ 16 * ε by linarith [hε.1])
    (show (47 / 30 : ℝ) ≤ 3 - 43 * ε by linarith [hε.2]) (by norm_num) (by linarith [hε.1])
  linarith [stageThreeB_polynomial_lower hε lower upper]



noncomputable def stageTwoPolynomial (ε x : ℝ) : ℝ :=
  (18 - 2 * ε) * x * (1 - 5 * x / 2) + (6 - 6 * ε) * x - (3 + ε)

/-- Monotonicity extends beyond 1/4 to cover the finite-error interval. -/
theorem stageTwoPolynomial_mono {ε x y : ℝ} (hε : Admissible ε)
    (hxy : x ≤ y) (hy : y ≤ 13 / 50) :
    stageTwoPolynomial ε x ≤ stageTwoPolynomial ε y := by
  have bound := mul_le_mul_of_nonneg_left (show x + y ≤ 13 / 25 by linarith)
    (show 0 ≤ 45 - 5 * ε by linarith [hε.2])
  have slope : 0 ≤ 24 - 8 * ε - (45 - 5 * ε) * (x + y) := by
    linarith [hε.2]
  have product := mul_nonneg (sub_nonneg.mpr hxy) slope
  unfold stageTwoPolynomial
  nlinarith only [product]

theorem stageTwoPolynomial_left_margin {ε : ℝ} (hε : Admissible ε)
    (strict : 0 < 2 - 60 * ε - 6 * ε ^ 2) :
    3 / 32 * (2 - 60 * ε - 6 * ε ^ 2) ≤
      stageTwoPolynomial ε ((1 - 5 * ε) / (4 - 4 * ε)) := by
  let a := (1 - 5 * ε) / (4 - 4 * ε)
  have ff : 0 < 4 - 4 * ε := by linarith [hε.2]
  have upper : a ≤ 1 / 4 := (div_le_iff₀ ff).mpr (by linarith [hε.1])
  have identity : stageTwoPolynomial ε a * (4 - 4 * ε) =
      (1 - 5 * a / 2) * (2 - 60 * ε - 6 * ε ^ 2) := by
    dsimp [stageTwoPolynomial, a]
    have hne : 1 - ε ≠ 0 := by linarith [hε.2]
    field_simp [ff.ne', hne]
    ring
  have productPositive := mul_pos (show 0 < 1 - 5 * a / 2 by linarith) strict
  rw [← identity] at productPositive
  have positive := pos_of_mul_pos_left productPositive ff.le
  have product := mul_nonneg (show 0 ≤ 1 / 4 - a by linarith) strict.le
  have offset := mul_nonneg (show 0 ≤ 4 * ε by linarith [hε.1]) positive.le
  change 3 / 32 * (2 - 60 * ε - 6 * ε ^ 2) ≤ stageTwoPolynomial ε a
  nlinarith only [identity, product, offset]




theorem epsilon_one_over_33_strict :
    Admissible (1 / 33 : ℝ) ∧ 0 < 2 - 60 * (1 / 33 : ℝ) - 6 * (1 / 33 : ℝ) ^ 2 := by
  norm_num [Admissible]




end BinStretching
