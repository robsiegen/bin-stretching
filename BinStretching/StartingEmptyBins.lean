module

public import BinStretching.StartingVolumeSum
public import BinStretching.EmptyBins

/-! # Explicit empty-bin guarantees for actual starting-phase runs -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem counted_volume_upper {m : ℕ} {ε : ℝ} {s : State m} (beforeTrigger : ¬Trigger ε s) :
    (∑ b, countedBin ε s (quarterExceptionsFor s) b) <
      (3 + ε) * ((m : ℝ) - count s.tag Tag.heavyComplete) + 12 * count s.tag Tag.heavyComplete +
      ((count s.tag Tag.quarterBonus : ℝ) + tagCount s.tag .niceThree) * (9 - ε) + 100 * (9 - ε) := by
  have upper := lt_of_not_ge beforeTrigger
  change (∑ b, countedBin ε s (quarterExceptionsFor s) b) <
    (3 + ε) * (m : ℝ) + ((count s.tag Tag.completeBin : ℝ) + tagCount s.tag .quarterBig + 100) * (9 - ε) at upper
  have partition : (count s.tag Tag.completeBin : ℝ) + tagCount s.tag .quarterBig =
      count s.tag Tag.heavyComplete + count s.tag Tag.quarterBonus + tagCount s.tag .niceThree := by
    exact_mod_cast complete_quarter_partition s.tag
  rw [partition] at upper
  nlinarith

theorem Result.empty_bins_volume_bound {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (low : 0 < count result.final.tag Tag.lowStart)
    (beforeTrigger : ¬Trigger ε result.final) :
    (1 - 5 * ε) * ((m : ℝ) - count result.final.tag Tag.heavyComplete) +
      4 * ε * count result.final.tag Tag.heavyComplete +
      (2 + 8 * ε) * tagCount result.final.tag .niceThree - (963 - 131 * ε) <
      (4 - 4 * ε) * tagCount result.final.tag .empty := by
  have lower := result.counted_volume_lower hε low (quarterExceptionsFor result.final)
  have upper := counted_volume_upper beforeTrigger
  nlinarith

theorem starting_volume_error_bound {ε : ℝ} (hε : Admissible ε) {m : ℕ} (large : 16000 ≤ m) :
    963 - 131 * ε ≤ (4 - 4 * ε) * (m : ℝ) / 64 := by
  have bins : (16000 : ℝ) ≤ m := by exact_mod_cast large
  have coefficient : (58 : ℝ) / 15 ≤ 4 - 4 * ε := by linarith [hε.2]
  have product := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  nlinarith [hε.1]

theorem Result.empty_bins_positive_fraction {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (large : 16000 ≤ m)
    (low : 0 < count result.final.tag Tag.lowStart) (beforeTrigger : ¬Trigger ε result.final) :
    (m : ℝ) / 64 < tagCount result.final.tag .empty := by
  exact BinStretching.empty_bins_positive_fraction hε m (count result.final.tag Tag.heavyComplete)
    (tagCount result.final.tag .empty) (tagCount result.final.tag .niceThree) (963 - 131 * ε)
    (Nat.cast_nonneg _) (by exact_mod_cast count_le_bins result.final.tag Tag.heavyComplete)
    (Nat.cast_nonneg _) (result.empty_bins_volume_bound hε low beforeTrigger)
    (starting_volume_error_bound hε large)

theorem Result.has_empty_of_lowStart {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (large : 16000 ≤ m)
    (low : 0 < count result.final.tag Tag.lowStart) (beforeTrigger : ¬Trigger ε result.final) :
    ∃ b, result.final.tag b = .empty := by
  have bound := result.empty_bins_positive_fraction hε large low beforeTrigger
  have positive : 0 < tagCount result.final.tag .empty := by
    have bins : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have realPositive : (0 : ℝ) < tagCount result.final.tag .empty := by linarith
    exact_mod_cast realPositive
  rw [tagCount, ← selected_card] at positive
  obtain ⟨b, member⟩ := Finset.card_pos.mp positive
  exact ⟨b, by simpa [selected] using member⟩

end BinStretching.Starting
