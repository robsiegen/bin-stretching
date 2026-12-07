module

public import BinStretching.ExhaustionThreshold

/-! # The numerical range shared by all completion theorems

This module has no dependency on a starting or fill-up execution. Both the
physical-completion corollaries and the uniform online strategy use these
same numerical conditions and eventual-threshold proof.
-/

@[expose] public section

namespace BinStretching.Starting

/-- The sharper rational endpoint bound, or the uniform strict-margin bound. -/
def CompletionRange (ε : ℝ) (m : ℕ) : Prop :=
  64000064 ≤ m ∧ (ε = (1 / 33 : ℝ) ∨
    (0 < 2 - 60 * ε - 6 * ε ^ 2 ∧
      10000000 ≤ (2 - 60 * ε - 6 * ε ^ 2) * ((m : ℝ) / 64 - 1)))

theorem exists_completion_threshold {ε : ℝ} (strict : 0 < 2 - 60 * ε - 6 * ε ^ 2) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 64000064 ≤ m ∧
      10000000 ≤ (2 - 60 * ε - 6 * ε ^ 2) * ((m : ℝ) / 64 - 1) := by
  let g := 2 - 60 * ε - 6 * ε ^ 2
  obtain ⟨N, above⟩ := exists_nat_gt (max (64000064 : ℝ) (64 * (10000000 / g + 1)))
  refine ⟨N, ?_⟩
  intro m large
  have cast : (N : ℝ) ≤ m := by exact_mod_cast large
  have first : (64000064 : ℝ) ≤ m := (le_max_left _ _).trans (above.le.trans cast)
  have second : 64 * (10000000 / g + 1) ≤ (m : ℝ) := (le_max_right _ _).trans (above.le.trans cast)
  refine ⟨by exact_mod_cast first, ?_⟩
  have quotient : 10000000 / g ≤ (m : ℝ) / 64 - 1 := by linarith
  have paid := mul_le_mul_of_nonneg_left quotient strict.le
  rw [mul_div_cancel₀ _ (show g ≠ 0 from ne_of_gt strict)] at paid
  exact paid

end BinStretching.Starting
