module

public import BinStretching.OrderedPrefixBounds
public import BinStretching.FirstFitLowerCapacity

/-! # Capped comparison capacities suffice for the sorted First Fit credit bound -/

@[expose] public section

namespace BinStretching.OrderedFirstFit

open scoped BigOperators



theorem capped_credit (capacity released base : ℝ) (hr : 0 ≤ released) (hb : base ≤ capacity + released) :
    base ≤ min capacity base + released := by
  by_cases hc : capacity ≤ base
  · rw [min_eq_left hc]
    exact hb
  · rw [min_eq_right (le_of_not_ge hc)]
    linarith

theorem Run.firstSmall_capped {m : ℕ} {ε : ℝ} (hε : Admissible ε)
    {capacity released : Fin m → ℝ} {s : State m}
    (h : Run 2 capacity (fun _ => (10 + 6 * ε) / 3) s)
    (hc : ∀ i, 10 + 6 * ε ≤ capacity i) (hr : ∀ i, 0 ≤ released i)
    (hmono : Monotone (fun i => min (capacity i) (12 + 4 * ε)))
    (hb : ∀ i, 12 + 4 * ε ≤ capacity i + released i) :
    (9 - ε) * ((s.opened - 2 : ℕ) : ℝ) ≤ volume released s := by
  have hp := h.sorted_credit_lower (k := 3) (by decide)
    (fun i => by linarith [hc i, hε.1]) (fun _ => by linarith [hε.1])
    (fun i => by norm_num; linarith [hc i])
    (fun i => min (capacity i) (12 + 4 * ε)) (fun _ => min_le_left _ _) hmono hr
    (12 + 4 * ε) (fun i => capped_credit _ _ _ (hr i) (hb i))
  norm_num only [Nat.cast_ofNat] at hp
  have hn : (0 : ℝ) ≤ ((s.opened - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [hε.1]

theorem Run.stageOneQuarter_capped {m : ℕ} {ε : ℝ} (hε : Admissible ε)
    {capacity released : Fin m → ℝ} {s : State m}
    (h : Run 1 capacity (fun _ => (9 - ε) / 2) s)
    (hc : ∀ i, 10 + 6 * ε ≤ capacity i) (hr : ∀ i, 0 ≤ released i)
    (hmono : Monotone (fun i => min (capacity i) (12 + 4 * ε)))
    (hb : ∀ i, 12 + 4 * ε ≤ capacity i + released i) :
    (9 - ε) * ((s.opened - 1 : ℕ) : ℝ) - 2 * (12 + 4 * ε) / 3 ≤
      volume released s + (s.opened : ℝ) := by
  have hp := h.sorted_credit_lower (k := 2) (by decide)
    (fun i => by linarith [hc i, hε.1]) (fun _ => by linarith [hε.2])
    (fun i => by norm_num; linarith [hc i, hε.1])
    (fun i => min (capacity i) (12 + 4 * ε)) (fun _ => min_le_left _ _) hmono hr
    (12 + 4 * ε) (fun i => capped_credit _ _ _ (hr i) (hb i))
  norm_num only [Nat.cast_ofNat] at hp
  have hcast : ((s.opened - 1 : ℕ) : ℝ) ≤ ((s.opened - 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show s.opened - 1 ≤ s.opened - 2 + 1 by omega)
  have hn : (0 : ℝ) ≤ ((s.opened - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hcast (show 0 ≤ 9 - ε by linarith [hε.2])
  by_cases hz : s.opened = 0
  · simp only [hz, Nat.zero_sub, Nat.cast_zero, mul_zero, zero_sub, add_zero]
    have hv := h.volume_nonneg (fun i => by linarith [hc i, hε.1]) hr
    linarith [hε.1]
  · have hs : ((s.opened - 2 : ℕ) : ℝ) + 1 ≤ (s.opened : ℝ) := by
      exact_mod_cast (show s.opened - 2 + 1 ≤ s.opened by omega)
    nlinarith [hε.1]

end BinStretching.OrderedFirstFit
