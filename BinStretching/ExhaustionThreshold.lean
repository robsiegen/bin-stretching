module

public import BinStretching.ExhaustionAlgebra
public import Mathlib.Analysis.Real.Sqrt

/-!
# The strict ε threshold in the exhaustion proof

This verifies the exact square-root endpoint and its relationship to the
polynomial needed by Stage 2. Equality at the endpoint is excluded.
-/

@[expose] public section

namespace BinStretching

theorem exhaustion_threshold_iff {ε : ℝ} (hε : 0 ≤ ε) :
    0 < 2 - 60 * ε - 6 * ε ^ 2 ↔ ε < 2 * Real.sqrt (19 / 3 : ℝ) - 5 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 19 / 3 by norm_num)
  have hn := Real.sqrt_nonneg (19 / 3 : ℝ)
  constructor
  · intro hp
    by_contra ht
    have hm := mul_nonneg
      (show 0 ≤ ε + 5 - 2 * Real.sqrt (19 / 3 : ℝ) by linarith)
      (show 0 ≤ ε + 5 + 2 * Real.sqrt (19 / 3 : ℝ) by linarith)
    nlinarith
  · intro ht
    have hm := mul_pos
      (show 0 < 2 * Real.sqrt (19 / 3 : ℝ) - (ε + 5) by linarith)
      (show 0 < 2 * Real.sqrt (19 / 3 : ℝ) + (ε + 5) by linarith)
    nlinarith

theorem exhaustion_threshold_bounds :
    (1 : ℝ) / 33 < 2 * Real.sqrt (19 / 3 : ℝ) - 5 ∧
      2 * Real.sqrt (19 / 3 : ℝ) - 5 < (1 : ℝ) / 30 := by
  constructor
  · exact (exhaustion_threshold_iff (by norm_num)).mp epsilon_one_over_33_strict.2
  · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 19 / 3 by norm_num)
    have hn := Real.sqrt_nonneg (19 / 3 : ℝ)
    nlinarith

/-- The paper's stated open interval supplies all uniform hypotheses
and the extra strict condition needed by Stage 2. -/
theorem exhaustion_interval_conditions {ε : ℝ}
    (hlo : (1 : ℝ) / 33 ≤ ε) (hhi : ε < 2 * Real.sqrt (19 / 3 : ℝ) - 5) :
    Admissible ε ∧ 0 < 2 - 60 * ε - 6 * ε ^ 2 := by
  refine ⟨⟨hlo, (hhi.trans exhaustion_threshold_bounds.2).le⟩, ?_⟩
  exact (exhaustion_threshold_iff (by linarith)).mpr hhi

end BinStretching
