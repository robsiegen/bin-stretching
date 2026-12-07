module

public import BinStretching.FillUpExecution
public import BinStretching.PhysicalInitialization

/-! # The conserved physical budget supplies the promotion reserve -/

@[expose] public section

namespace BinStretching.FillUpExecution

open scoped BigOperators

noncomputable def remaining {m : ℕ} (ε : ℝ) (s : State m) : ℝ :=
  (s.physical.packing.Φ + ∑ i, s.physical.packing.ignored i) / (10 + 6 * ε)

/-- The initial budget supplies a concrete initial ordered special set. -/
theorem initialization_exists {m : ℕ} (unused : Finset (Fin m)) (ignored : Fin m → ℝ)
    (initialΦ : ℝ) {ε δ : ℝ} (hi : ∀ i, 0 ≤ ignored i) (hΦ : 0 ≤ initialΦ)
    (hε : Admissible ε) (hδ : δ ≤ 4)
    (budget : initialΦ + ∑ i, ignored i ≤ ((unused.card : ℝ) - 100 + δ) * (9 - ε)) :
    ∃ special : Finset (Fin m), special ⊆ unused ∧
      (special.card : ℝ) = (⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉ : ℝ) + 20 ∧
      BinPool.Ordered (BinPool.initial unused special) ∧ special.card + 63 < unused.card := by
  have hn : 0 ≤ initialΦ + ∑ i, ignored i := add_nonneg hΦ (Finset.sum_nonneg (fun i _ => hi i))
  have h9 : 0 < 9 - ε := by linarith [hε.2]
  have hu : 96 ≤ (unused.card : ℝ) := by nlinarith
  exact initial_special_exists unused hε hu

end BinStretching.FillUpExecution
