module

public import BinStretching.StartingHeavyHistory

/-! # A pointwise lower estimate for counted volume -/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

def Tag.quarterBonus : Tag → Bool
  | .quarterBig | .quarterOneFive | .quarterTwoFive => true
  | _ => false

theorem countedBin_lower {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (exactBins : ExactBins s)
    (smallVolume : SmallVolumeInvariant ε s) (exceptions : Finset (Fin m)) (b : Fin m) :
    (if (s.tag b).regular then 4 - 4 * ε else 0) +
      (if (s.tag b).heavyComplete then s.assigned b else 0) +
      (if (s.tag b).quarterBonus then 9 - ε else 0) +
      (if s.tag b = .niceThree then 11 + 7 * ε else 0) -
      (if (s.tag b).q1 then 1 - ε else 0) +
      (if (s.tag b).q2 then 2 - 2 * ε else 0) -
      (if LowSmall ε s b then 4 - 4 * ε else 0) -
      (if (s.tag b).exceptional then 4 - 4 * ε else 0) ≤ countedBin ε s exceptions b := by
  have content := ready.contents b
  cases tag : s.tag b
  all_goals simp only [tag, Tag.regular, Tag.heavyComplete, Tag.quarterBonus,
    Tag.q1, Tag.q2, Tag.exceptional, Bool.false_eq_true, ite_false, ite_true,
    countedBin, reduceCtorEq, add_zero, zero_add, sub_zero]
  all_goals rw [tag] at content
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp only [notLow, ite_false, sub_zero]
    exact ready.account.1 b
  · split_ifs with low
    · ring_nf; rfl
    · simpa only [sub_zero] using smallVolume.small_lower ready.contents b tag low
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp only [notLow, ite_false, sub_zero]
    split_ifs
    · linarith
    · have eq := exactBins.assigned_eq_virtual b (by simp [tag, Tag.exactContents])
      have level := content.quarterOne_level
      linarith [level.1]
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp only [notLow, ite_false, sub_zero]
    linarith
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    have quarter := (originalQuarter_spec ready b (by simp [tag, Tag.q1])).1.1
    simp only [notLow, ite_false, sub_zero]
    linarith
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    have quarter := (originalQuarter_spec ready b (by simp [tag, Tag.q1])).1.1
    simp only [notLow, ite_false, sub_zero]
    linarith
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp only [notLow, ite_false, sub_zero]
    obtain ⟨q, r, quarter, other, five⟩ := content
    have bound := five.volume quarter other
    have eq := exactBins.assigned_eq_virtual b (by simp [tag, Tag.exactContents])
    linarith
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp [notLow]
  · split_ifs <;> linarith [hε.2]
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp [notLow]
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp [notLow]
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp [notLow]
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp [notLow]
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp only [notLow, ite_false, sub_zero]
    have volume := content.niceThree_level
    have eq := exactBins.assigned_eq_virtual b (by simp [tag, Tag.exactContents])
    linarith
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp [notLow]
  · have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp [notLow]

end BinStretching.Starting
