module

public import BinStretching.StartingAssignedGeometry
public import BinStretching.StartingVolumeSum

/-! # Actual accounting levels are paid for by counted starting volume

The discrepancy is bounded explicitly by the two small exceptions, the
fifteen quarter exceptions, and the four exceptional bins. A separate
first-crossing estimate is needed to bound counted volume at the transition.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def regularLevelSum {m : ℕ} (ε : ℝ) (s : State m) : ℝ :=
  ∑ b, if (s.tag b).regular then accountingLevel ε s b else 0

theorem accountingLevel_counted {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (exactBins : ExactBins s)
    (smallVolume : SmallVolumeInvariant ε s) (exceptions : Finset (Fin m)) (b : Fin m) :
    (if (s.tag b).regular then accountingLevel ε s b else 0) +
      (if (s.tag b).heavyComplete then s.assigned b else 0) +
      (if (s.tag b).quarterBonus then 9 - ε else 0) +
      (if s.tag b = .niceThree then 9 - ε else 0) ≤
      countedBin ε s exceptions b +
      (if LowSmall ε s b then 4 - 4 * ε else 0) +
      (if b ∈ exceptions then 1 - ε else 0) +
      (if (s.tag b).exceptional then 6 + 4 * ε else 0) := by
  have quarterError : 0 ≤ (if b ∈ exceptions then 1 - ε else 0 : ℝ) := by
    split_ifs <;> linarith [hε.2]
  have smallError : 0 ≤ (if LowSmall ε s b then 4 - 4 * ε else 0 : ℝ) := by
    split_ifs <;> linarith [hε.2]
  have content := ready.contents b
  cases tag : s.tag b
  all_goals simp only [tag, Tag.regular, Tag.heavyComplete, Tag.quarterBonus,
    Tag.exceptional, Bool.false_eq_true, ite_false, ite_true, countedBin,
    accountingLevel, reduceCtorEq, add_zero, zero_add]
  all_goals rw [tag] at content
  · linarith [ready.account.1 b]
  · by_cases low : LowSmall ε s b
    · have smalls : SmallContents ε (s.virtual b) := content
      have upper := ready.upper b (by simp [tag])
      have bound := low.2
      rw [smalls.smallPart_eq] at bound
      simp only [low, ite_true]
      rw [max_eq_left (by linarith)]
      linarith
    · simp only [low, ite_false]
      rw [max_eq_right (smallVolume.small_lower ready.contents b tag low)]
      linarith
  · have origin := originalQuarter_spec ready b (by simp [tag, Tag.q1])
    have bounds := origin.1
    rw [tag] at origin
    have eq := exactBins.assigned_eq_virtual b (by simp [tag, Tag.exactContents])
    rw [origin.2, List.sum_singleton] at eq
    have notLow : ¬LowSmall ε s b := by simp [LowSmall, tag, Tag.smallBin]
    simp only [notLow, ite_false, add_zero]
    split_ifs <;> linarith [bounds.2]
  · linarith
  · linarith
  · linarith
  · obtain ⟨q, r, quarter, other, five⟩ := content
    have volume := five.volume quarter other
    have eq := exactBins.assigned_eq_virtual b (by simp [tag, Tag.exactContents])
    linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · have volume := content.niceThree_level
    have eq := exactBins.assigned_eq_virtual b (by simp [tag, Tag.exactContents])
    linarith
  · linarith
  · linarith

theorem Result.accounting_sum_counted {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) :
    regularLevelSum ε result.final +
      (∑ b, if (result.final.tag b).heavyComplete then result.final.assigned b else 0) +
      ((count result.final.tag Tag.quarterBonus : ℝ) + tagCount result.final.tag .niceThree) * (9 - ε) ≤
      (∑ b, countedBin ε result.final (quarterExceptionsFor result.final) b) + (47 - 7 * ε) := by
  have total := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    accountingLevel_counted result.history.state.ready hε result.exactBins
      (result.small_volume_invariant hε) (quarterExceptionsFor result.final) b)
  have nice : (∑ b, if result.final.tag b = .niceThree then 9 - ε else 0) =
      (tagCount result.final.tag .niceThree : ℝ) * (9 - ε) := by
    simpa only [beq_iff_eq, tagCount] using sum_tag_weight result.final.tag (· == Tag.niceThree) (9 - ε)
  have small : (∑ b, if LowSmall ε result.final b then 4 - 4 * ε else 0) =
      ((Finset.univ.filter (LowSmall ε result.final)).card : ℝ) * (4 - 4 * ε) := by
    rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul]
  have quarter : (∑ b : Fin m, if b ∈ quarterExceptionsFor result.final then 1 - ε else 0) =
      ((quarterExceptionsFor result.final).card : ℝ) * (1 - ε) := by simp; ring
  simp only [Finset.sum_add_distrib, sum_tag_weight, nice, small, quarter] at total
  have hs : ((Finset.univ.filter (LowSmall ε result.final)).card : ℝ) ≤ 2 := by
    exact_mod_cast result.small_exceptions hε
  have hq : ((quarterExceptionsFor result.final).card : ℝ) ≤ 15 := by
    exact_mod_cast quarterExceptionsFor_bound result.history.state.balanced
  have he : (count result.final.tag Tag.exceptional : ℝ) ≤ 4 := by
    exact_mod_cast exceptional_bound result.history.state.middle result.history.nice
  have se := mul_le_mul_of_nonneg_right hs (show 0 ≤ 4 - 4 * ε by linarith [hε.2])
  have qe := mul_le_mul_of_nonneg_right hq (show 0 ≤ 1 - ε by linarith [hε.2])
  have ee := mul_le_mul_of_nonneg_right he (show 0 ≤ 6 + 4 * ε by linarith [hε.1])
  change (∑ b, if (result.final.tag b).regular then accountingLevel ε result.final b else 0) + _ + _ ≤ _
  nlinarith


end BinStretching.Starting
