module

public import BinStretching.StartingLevelPotential
public import BinStretching.StartingTwoPhase

/-! # The initial accounting-level budget follows from the actual first crossing

No counted-volume overshoot hypothesis is supplied. The last guarded
arrival changes a bounded potential by at most 21; all matching and
cleanup operations decrease it. This yields an explicit uniform error.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem Result.heavy_lower_before_low_step {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (t : State m)
    (step : advance ε result.final x = some t) (low : 0 < count t.tag Tag.lowStart) :
    (count result.final.tag Tag.heavyComplete : ℝ) * (12 + 4 * ε) - 2 * (12 + 4 * ε) ≤
      ∑ b, if (result.final.tag b).heavyComplete then result.final.assigned b else 0 := by
  by_cases oldLow : 0 < count result.final.tag Tag.lowStart
  · exact result.heavy_assigned_lower hε oldLow
  unfold advance at step
  cases found : dispatch ε result.final x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    rw [postprocess_lowStart_count] at low
    have reset : choice.rule.resetsVolume = true := by
      by_contra noReset
      have target := ((dispatch_heavy_routing choice found).2.2 (Bool.eq_false_iff.mpr noReset)).1
      have counts := count_update result.final.tag Tag.lowStart choice.bin choice.target
      simp only [target, Bool.false_eq_true, ite_false, Nat.add_zero] at counts
      change 0 < count (Function.update result.final.tag choice.bin choice.target) Tag.lowStart at low
      omega
    have total := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
      show (if (result.final.tag b).heavyComplete then 12 + 4 * ε else 0) ≤
        (if (result.final.tag b).heavyComplete then result.final.assigned b else 0) from by
        by_cases complete : (result.final.tag b).heavyComplete = true
        · simp only [complete, ite_true]
          exact dispatch_reset_heavy hε result.frozen_volume choice found reset b complete
        · simp [complete])
    rw [sum_tag_weight] at total
    linarith [hε.1]

theorem Result.levelPotential_before_low_step {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (beforeTrigger : ¬Trigger ε result.final)
    (t : State m) (step : advance ε result.final x = some t) (low : 0 < count t.tag Tag.lowStart) :
    levelPotential ε result.final ≤ (3 + ε) * (m : ℝ) + 971 := by
  have account := result.accounting_sum_counted hε
  have heavy := result.heavy_lower_before_low_step hε t step low
  have upper := counted_volume_upper beforeTrigger
  have imbalance : (count result.final.tag Tag.q1 : ℝ) - 2 * count result.final.tag Tag.q2 ≤ 15 := by
    have bound : (count result.final.tag Tag.q1 : ℝ) ≤ 2 * count result.final.tag Tag.q2 + 15 := by
      exact_mod_cast result.quarter_count_bounds.2
    linarith
  have correction := mul_le_mul_of_nonneg_left imbalance (show 0 ≤ 4 * ε by linarith [hε.1])
  have heavyNonneg : 0 ≤ 4 * ε * (count result.final.tag Tag.heavyComplete : ℝ) :=
    mul_nonneg (by linarith [hε.1]) (Nat.cast_nonneg _)
  rw [levelPotential_formula]
  nlinarith [hε.1]

theorem UntilGoodTrace.last_step {m : ℕ} {ε : ℝ} {s t : State m} {xs : List ℝ}
    (trace : UntilGoodTrace ε s xs t) :
    (xs = [] ∧ s = t) ∨ ∃ past x before,
      xs = past ++ [x] ∧ UntilGoodTrace ε s past before ∧
      ¬Trigger ε before ∧ advance ε before x = some t := by
  induction trace with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons s next t x rest notGood beforeTrigger empty step later ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨past, y, before, split, earlier, guard, last⟩
    · exact ⟨[], x, s, rfl, .nil _, beforeTrigger, step⟩
    · exact ⟨x :: past, y, before, by simp only [List.cons_append, split],
        .cons notGood beforeTrigger empty step earlier, guard, last⟩

theorem Checkpoint.accounting_level_budget {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (low : 0 < count checkpoint.final.tag Tag.lowStart) :
    regularLevelSum ε checkpoint.final ≤
      (3 + ε) * ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete) + 992 := by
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
    have positive : 0 ≤ x := by
      apply checkpoint.prefixResult.consumed_nonneg
      change x ∈ checkpoint.consumed
      rw [split]
      exact List.mem_append_right _ (by simp)
    have upper := earlier.levelPotential_before_low_step hε guard checkpoint.final last low
    have growth := levelPotential_advance earlier.history.state.ready hε positive last
    have balance : 2 * (count checkpoint.final.tag Tag.q2 : ℝ) ≤ count checkpoint.final.tag Tag.q1 := by
      exact_mod_cast checkpoint.prefixResult.quarter_count_bounds.1
    have correction := mul_nonneg (show 0 ≤ 4 * ε by linarith [hε.1]) (sub_nonneg.mpr balance)
    rw [levelPotential_formula] at growth
    nlinarith

theorem Checkpoint.lowLevel_count {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (low : 0 < count checkpoint.final.tag Tag.lowStart) :
    6 * (1 - ε) * ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete) -
      2 * (9 - ε) * tagCount checkpoint.final.tag .empty - 3968 - 60 * (1 - ε) ≤
      3 * (1 + 7 * ε) * (lowLevelBins ε checkpoint.final).card := by
  have bound := checkpoint.prefixResult.lowLevel_count_of_volume hε (checkpoint.accounting_level_budget hε low)
  simpa only [show checkpoint.prefixResult.final = checkpoint.final from rfl,
    show (4 : ℝ) * 992 = 3968 by norm_num] using bound

end BinStretching.Starting
