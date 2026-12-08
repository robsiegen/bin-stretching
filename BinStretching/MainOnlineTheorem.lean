module

public import BinStretching.StartingUniformOnline
public import BinStretching.OnlineNormalization

/-! # The manuscript's main online bin-stretching theorem

The quantified strategy sees only earlier item sizes and the current item.
Offline capacity is one and every item has strictly positive size. Repeated
sizes retain their list positions. The strict epsilon endpoint is not included.
-/

@[expose] public section

namespace BinStretching.OnlinePacking

/-- Asymptotic bin stretching with unit offline capacity: beyond one
bin-count threshold, a single online strategy for each `m` handles every
feasible finite input within the stated load ratio. The threshold and the
strategy are chosen before the input. -/
def EventuallyUnitOnline (ratio : ℝ) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ strategy : Strategy m, strategy.UnitCorrect ratio

theorem EventuallyOnline.normalized {ε : ℝ} (online : EventuallyOnline ε) :
    EventuallyUnitOnline (3 / 2 - ε / 6) := by
  obtain ⟨N, strategies⟩ := online
  refine ⟨N, ?_⟩
  intro m large
  obtain ⟨strategy, correct⟩ := strategies m large
  exact ⟨strategy.normalized, by simpa only [normalized_ratio] using correct.normalized⟩

/-- Main bin-stretching theorem in unit-capacity notation.

For each fixed ε in the displayed interval, sufficiently many bins admit
ONE online strategy that packs EVERY finite list of positive sizes which
fits offline into at most that many unit bins. Each algorithm bin has load at most
`3 / 2 - ε / 6`. `Strategy` restricts observations to earlier sizes and the
current arrival; `UnitFeasible` supplies the offline promise.

The quantifier order matters: the strategy may depend on ε and `m`, but
not on the input list. The conclusion is asymptotic in `m`, and the upper
ε endpoint is strict. It does not assert attainment of the limiting ratio.
`manuscript_main_physical` states the same guarantee with physical insertion
traces, item conservation and continuation from the exact earlier bins. -/
theorem manuscript_main {ε : ℝ}
    (lower : (1 : ℝ) / 33 ≤ ε) (upper : ε < 2 * Real.sqrt (19 / 3 : ℝ) - 5) :
    -- One threshold, for the fixed ε.
    ∃ N : ℕ,
    -- Every sufficiently large number of bins.
    ∀ m : ℕ, N ≤ m →
    -- One strategy chosen before the input.
    ∃ strategy : Strategy m,
    -- Every finite list of positive sizes satisfying the offline capacity-1 promise.
    ∀ xs : List ℝ, UnitFeasible m xs →
    -- The load of every algorithm bin is bounded by the stretch factor.
    ∀ b : Fin m, binSum (strategy.assignment xs) xs.get b ≤ 3 / 2 - ε / 6 :=
  (Starting.manuscript_interval_online lower upper).normalized

theorem ratio_148_over_99 {m : ℕ} (large : 64000064 ≤ m) :
    ∃ strategy : Strategy m, strategy.UnitCorrect (148 / 99) := by
  obtain ⟨strategy, correct⟩ := Starting.online_strategy_large large
  exact ⟨strategy.normalized, by simpa only [ratio_at_one_over_33] using correct.normalized⟩

theorem ratio_148_over_99_lt_decimal : (148 / 99 : ℝ) < 1.495 := by norm_num

/-- The infimum approached as ε increases to the excluded endpoint.
`ratios_arbitrarily_close` gives ratios strictly above this value and as
close as desired. No theorem here claims the endpoint value itself. -/
noncomputable def limitingRatio : ℝ := (28 - 4 * Real.sqrt (19 / 3 : ℝ)) / 12

theorem limitingRatio_eq : limitingRatio = 3 / 2 - (2 * Real.sqrt (19 / 3 : ℝ) - 5) / 6 := by
  unfold limitingRatio
  ring

theorem limitingRatio_lt_decimal : limitingRatio < 1.494463 := by
  have square := Real.sq_sqrt (show (0 : ℝ) ≤ 19 / 3 by norm_num)
  have nonneg := Real.sqrt_nonneg (19 / 3 : ℝ)
  unfold limitingRatio
  nlinarith

/-- For every positive tolerance, obtain a proved asymptotic ratio
strictly between the limiting value and that value plus the tolerance.
Choose ε in the intersection of its allowed interval and the interval
that gives the desired accuracy. -/
theorem ratios_arbitrarily_close {δ : ℝ} (positive : 0 < δ) :
    ∃ ratio : ℝ, limitingRatio < ratio ∧ ratio < limitingRatio + δ ∧ EventuallyUnitOnline ratio := by
  obtain ⟨ε, above, upper⟩ := exists_between
    (show max ((1 : ℝ) / 33) (2 * Real.sqrt (19 / 3 : ℝ) - 5 - 6 * δ) <
        2 * Real.sqrt (19 / 3 : ℝ) - 5 from
      max_lt exhaustion_threshold_bounds.1 (by linarith))
  have lower := lt_of_le_of_lt (le_max_left _ _) above
  have near := lt_of_le_of_lt (le_max_right _ _) above
  refine ⟨3 / 2 - ε / 6, ?_, ?_, (Starting.manuscript_interval_online lower.le upper).normalized⟩
  · rw [limitingRatio_eq]
    linarith
  · rw [limitingRatio_eq]
    linarith

end BinStretching.OnlinePacking
