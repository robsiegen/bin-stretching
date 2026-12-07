module

public import BinStretching.StartingTransitionLevels
public import BinStretching.StartingEmptyHistory

/-! # The actual transition retains a linear number of non-heavy bins

The last arrival may create the first small or single-quarter bin. In that
case the dispatch-derived heavy-volume bound still supplies the same
empty-bin estimate before the arrival.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem Result.empty_volume_before_low_step {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (beforeTrigger : ¬Trigger ε result.final)
    (t : State m) (step : advance ε result.final x = some t) (low : 0 < count t.tag Tag.lowStart) :
    (1 - 5 * ε) * ((m : ℝ) - count result.final.tag Tag.heavyComplete) +
      4 * ε * count result.final.tag Tag.heavyComplete +
      (2 + 8 * ε) * tagCount result.final.tag .niceThree - (963 - 131 * ε) <
      (4 - 4 * ε) * tagCount result.final.tag .empty := by
  have regular := counted_volume_regular_lower result.history hε result.exactBins
    (result.small_volume_invariant hε) (quarterExceptionsFor result.final)
  have heavy := result.heavy_lower_before_low_step hε t step low
  have upper := counted_volume_upper beforeTrigger
  have partition : (count result.final.tag Tag.regular : ℝ) + count result.final.tag Tag.heavyComplete +
      tagCount result.final.tag .empty = m := by exact_mod_cast regular_heavy_empty_partition result.final.tag
  have regularCount : (count result.final.tag Tag.regular : ℝ) =
      (m : ℝ) - count result.final.tag Tag.heavyComplete - tagCount result.final.tag .empty := by linarith
  rw [regularCount] at regular
  nlinarith

theorem Result.empty_fraction_before_low_step {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (large : 16000 ≤ m)
    (beforeTrigger : ¬Trigger ε result.final) (t : State m)
    (step : advance ε result.final x = some t) (low : 0 < count t.tag Tag.lowStart) :
    (m : ℝ) / 64 < tagCount result.final.tag .empty := by
  exact BinStretching.empty_bins_positive_fraction hε m (count result.final.tag Tag.heavyComplete)
    (tagCount result.final.tag .empty) (tagCount result.final.tag .niceThree) (963 - 131 * ε)
    (Nat.cast_nonneg _) (by exact_mod_cast count_le_bins result.final.tag Tag.heavyComplete)
    (Nat.cast_nonneg _) (result.empty_volume_before_low_step hε beforeTrigger t step low)
    (starting_volume_error_bound hε large)

theorem Checkpoint.empty_positive_fraction {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (large : 16000 ≤ m)
    (low : 0 < count checkpoint.final.tag Tag.lowStart) :
    (m : ℝ) / 64 - 1 < tagCount checkpoint.final.tag .empty := by
  obtain initial | ⟨past, x, before, split, trace, guard, last⟩ := checkpoint.trace.last_step
  · rw [← initial.2] at low
    simp [Starting.initial, count, Tag.lowStart] at low
  · have nonneg : ∀ y ∈ past, 0 ≤ y := by
      intro y member
      apply checkpoint.prefixResult.consumed_nonneg
      change y ∈ checkpoint.consumed
      rw [split]
      exact List.mem_append_left _ member
    let earlier := trace.trace.prefixResult hε nonneg
    have bound := earlier.empty_fraction_before_low_step hε large guard checkpoint.final last low
    have counts : (tagCount before.tag .empty : ℝ) ≤ tagCount checkpoint.final.tag .empty + 1 := by
      exact_mod_cast advance_empty_count last
    change (m : ℝ) / 64 < tagCount before.tag .empty at bound
    linarith

theorem Checkpoint.residual_positive_fraction {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (large : 16000 ≤ m)
    (low : 0 < count checkpoint.final.tag Tag.lowStart) :
    (m : ℝ) / 64 - 1 < (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by
  have empty := checkpoint.empty_positive_fraction hε large low
  have partition : (count checkpoint.final.tag Tag.regular : ℝ) + count checkpoint.final.tag Tag.heavyComplete +
      tagCount checkpoint.final.tag .empty = m := by exact_mod_cast regular_heavy_empty_partition checkpoint.final.tag
  linarith [Nat.cast_nonneg (α := ℝ) (count checkpoint.final.tag Tag.regular)]

end BinStretching.Starting
