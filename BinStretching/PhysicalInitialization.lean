module

public import BinStretching.PhysicalReserve

/-! # Constructing the initial ordered special set with the paper's size -/

@[expose] public section

namespace BinStretching

theorem initial_special_exists {m : ℕ} (unused : Finset (Fin m)) {ε : ℝ}
    (hε : Admissible ε) (hu : 96 ≤ (unused.card : ℝ)) :
    ∃ special : Finset (Fin m), special ⊆ unused ∧
      (special.card : ℝ) = (⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉ : ℝ) + 20 ∧
      BinPool.Ordered (BinPool.initial unused special) ∧ special.card + 63 < unused.card := by
  let c : ℤ := ⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉
  have hr := fillUp_ratio_bounds hε
  have hc : 0 ≤ c := by
    have hcr : (0 : ℝ) ≤ (c : ℝ) :=
      (mul_nonneg (by linarith [hr.2]) (Nat.cast_nonneg _)).trans (Int.le_ceil _)
    exact_mod_cast hcr
  let n : ℕ := c.toNat + 20
  have hn : (n : ℤ) = c + 20 := by dsimp [n]; omega
  have hnr : (n : ℝ) = (c : ℝ) + 20 := by exact_mod_cast hn
  have hreserve := fillUp_initial_reserve ((9 - ε) / (10 + 6 * ε)) unused.card hr.1 hu
  have hncard : n + 63 < unused.card := by
    have hh : (n : ℝ) + 63 < (unused.card : ℝ) := by dsimp [c] at hnr; linarith
    exact_mod_cast hh
  obtain ⟨special, hs, hsize, ho⟩ := BinPool.initial_selection unused n (by omega)
  refine ⟨special, hs, ?_, ho, ?_⟩
  · rw [hsize]
    exact hnr
  · rw [hsize]
    exact hncard

end BinStretching
