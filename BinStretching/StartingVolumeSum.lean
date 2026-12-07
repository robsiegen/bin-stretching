module

public import BinStretching.StartingCountedLower

/-! # The counted-volume lower bound with an explicit constant error -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem regular_heavy_empty_partition {m : ℕ} (s : Partition m) :
    count s Tag.regular + count s Tag.heavyComplete + tagCount s .empty = m := by
  simp only [count, tagCount, ← Finset.sum_add_distrib]
  have point : ∀ b : Fin m,
      (if (s b).regular then 1 else 0) + (if (s b).heavyComplete then 1 else 0) +
      (if s b == .empty then 1 else 0) = (1 : ℕ) := by
    intro b; cases s b <;> decide
  simp only [point, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem complete_quarter_partition {m : ℕ} (s : Partition m) :
    count s Tag.completeBin + tagCount s .quarterBig =
      count s Tag.heavyComplete + count s Tag.quarterBonus + tagCount s .niceThree := by
  simp only [count, tagCount, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _; cases s b <;> decide

theorem count_le_bins {m : ℕ} (s : Partition m) (p : Tag → Bool) : count s p ≤ m := by
  rw [← selected_card]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

theorem counted_volume_regular_lower {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (history : HistoryInvariant ε xs s) (hε : Admissible ε) (exactBins : ExactBins s)
    (smallVolume : SmallVolumeInvariant ε s) (exceptions : Finset (Fin m)) :
    (count s.tag Tag.regular : ℝ) * (4 - 4 * ε) +
      (∑ b, if (s.tag b).heavyComplete then s.assigned b else 0) +
      (count s.tag Tag.quarterBonus : ℝ) * (9 - ε) +
      (tagCount s.tag .niceThree : ℝ) * (11 + 7 * ε) - 39 * (1 - ε) ≤
      ∑ b, countedBin ε s exceptions b := by
  have total := Finset.sum_le_sum (s := Finset.univ)
    (fun b _ => countedBin_lower history.state.ready hε exactBins smallVolume exceptions b)
  have nice : (∑ b, if s.tag b = .niceThree then 11 + 7 * ε else 0) =
      (tagCount s.tag .niceThree : ℝ) * (11 + 7 * ε) := by
    simpa only [beq_iff_eq, tagCount] using sum_tag_weight s.tag (· == Tag.niceThree) (11 + 7 * ε)
  have small : (∑ b, if LowSmall ε s b then 4 - 4 * ε else 0) =
      ((Finset.univ.filter (LowSmall ε s)).card : ℝ) * (4 - 4 * ε) := by
    rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_tag_weight, nice, small] at total
  have balanced : (count s.tag Tag.q1 : ℝ) ≤ 2 * (count s.tag Tag.q2 : ℝ) + 15 := by
    have bound : count s.tag Tag.q1 ≤ 2 * count s.tag Tag.q2 + 15 := by
      have balance := history.state.balanced.2.1
      change count s.tag Tag.q1 + tagCount s.tag .halfQuarter ≤ 2 * count s.tag Tag.q2 + 15 at balance
      omega
    exact_mod_cast bound
  have smallBound : ((Finset.univ.filter (LowSmall ε s)).card : ℝ) ≤ 2 := by
    exact_mod_cast lowSmall_card_le_two history.state.ready hε history.used history.smallRejection
  have exceptional : (count s.tag Tag.exceptional : ℝ) ≤ 4 := by
    exact_mod_cast exceptional_bound history.state.middle history.nice
  have positive : 0 ≤ 1 - ε := by linarith [hε.2]
  have quarterLoss := mul_le_mul_of_nonneg_right balanced positive
  have smallLoss := mul_le_mul_of_nonneg_right smallBound (show 0 ≤ 4 - 4 * ε by linarith)
  have exceptionalLoss := mul_le_mul_of_nonneg_right exceptional (show 0 ≤ 4 - 4 * ε by linarith)
  nlinarith

theorem counted_volume_lower {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (history : HistoryInvariant ε xs s) (hε : Admissible ε) (exactBins : ExactBins s)
    (smallVolume : SmallVolumeInvariant ε s) (heavyVolume : HeavyVolumeInvariant ε s)
    (low : 0 < count s.tag Tag.lowStart) (exceptions : Finset (Fin m)) :
    (4 - 4 * ε) * ((m : ℝ) - count s.tag Tag.heavyComplete - tagCount s.tag .empty) +
      (12 + 4 * ε) * count s.tag Tag.heavyComplete +
      (count s.tag Tag.quarterBonus : ℝ) * (9 - ε) +
      (11 + 7 * ε) * tagCount s.tag .niceThree - (63 - 31 * ε) ≤
      ∑ b, countedBin ε s exceptions b := by
  have regular := counted_volume_regular_lower history hε exactBins smallVolume exceptions
  have heavy := heavyVolume.assigned_lower hε low
  have partition : (count s.tag Tag.regular : ℝ) + count s.tag Tag.heavyComplete + tagCount s.tag .empty = m := by
    exact_mod_cast regular_heavy_empty_partition s.tag
  have regularCount : (m : ℝ) - count s.tag Tag.heavyComplete - tagCount s.tag .empty =
      count s.tag Tag.regular := by linarith
  rw [regularCount]
  nlinarith

theorem Result.counted_volume_lower {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (low : 0 < count result.final.tag Tag.lowStart)
    (exceptions : Finset (Fin m)) :
    (4 - 4 * ε) * ((m : ℝ) - count result.final.tag Tag.heavyComplete - tagCount result.final.tag .empty) +
      (12 + 4 * ε) * count result.final.tag Tag.heavyComplete +
      (count result.final.tag Tag.quarterBonus : ℝ) * (9 - ε) +
      (11 + 7 * ε) * tagCount result.final.tag .niceThree - (63 - 31 * ε) ≤
      ∑ b, countedBin ε result.final exceptions b :=
  Starting.counted_volume_lower result.history hε result.exactBins (result.small_volume_invariant hε)
    (result.heavy_volume_invariant hε) low exceptions

end BinStretching.Starting
