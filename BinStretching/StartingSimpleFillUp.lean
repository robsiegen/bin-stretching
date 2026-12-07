module

public import BinStretching.StartingCompleteCount

/-! # Dense states preserve the absence of low bins until Simple Fill-Up is available -/

@[expose] public section

namespace BinStretching.Starting

noncomputable def DenseComplete {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  (3 + ε) / (4 - 2 * ε) * (m : ℝ) + 4 ≤ count s.tag Tag.completeBin

noncomputable def SimpleFillUp {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  DenseComplete ε s ∧ ∀ b, (s.tag b).completeBin = true → 13 - 3 * ε ≤ s.assigned b

theorem DenseComplete.advance {m : ℕ} {ε x : ℝ} {s t : State m}
    (before : DenseComplete ε s) (step : advance ε s x = some t) : DenseComplete ε t := by
  have counts : (count s.tag Tag.completeBin : ℝ) ≤ count t.tag Tag.completeBin := by
    exact_mod_cast advance_complete_count step
  exact before.trans counts

theorem dispatch_reset_simpleFillUp {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (frozen : FrozenInvariant ε s) (dense : DenseComplete ε s)
    (choice : Choice m) (found : dispatch ε s x = some choice) (reset : choice.rule.resetsVolume = true) :
    SimpleFillUp ε s := by
  refine ⟨dense, ?_⟩
  intro b complete
  have routing := (dispatch_heavy_routing choice found).2.1 reset
  have small : x ≤ 5 + ε := by
    have size := classify_range ε x
    rcases routing.1 with kind | kind <;> rw [kind] at size
    · exact size.small_upper hε
    · linarith [size.2, hε.1]
  have member : choice.rule ∈ [Rule.smallExisting, .smallBare, .smallEmpty, .quarterPair, .quarterBare, .quarterEmpty] := by
    cases rule : choice.rule <;> simp_all [Rule.resetsVolume]
  exact (stepOne_complete_heavy hε frozen small (dispatch_stepTwo_rejections choice found member) b complete).le

theorem dispatch_no_low_before_simpleFillUp {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (frozen : FrozenInvariant ε s) (dense : DenseComplete ε s)
    (low : count s.tag Tag.lowStart = 0) (notGood : ¬SimpleFillUp ε s)
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    count (put s choice.bin x choice.target).tag Tag.lowStart = 0 := by
  have noReset : choice.rule.resetsVolume = false := by
    apply Bool.eq_false_iff.mpr
    intro reset
    exact notGood (dispatch_reset_simpleFillUp hε frozen dense choice found reset)
  have target := ((dispatch_heavy_routing choice found).2.2 noReset).1
  have counts := count_update s.tag Tag.lowStart choice.bin choice.target
  simp only [low, target, Bool.false_eq_true, ite_false, Nat.add_zero] at counts
  change count (Function.update s.tag choice.bin choice.target) Tag.lowStart = 0
  omega

theorem advance_no_low_before_simpleFillUp {m : ℕ} {ε x : ℝ} {s t : State m}
    (hε : Admissible ε) (frozen : FrozenInvariant ε s) (dense : DenseComplete ε s)
    (low : count s.tag Tag.lowStart = 0) (notGood : ¬SimpleFillUp ε s)
    (step : advance ε s x = some t) : count t.tag Tag.lowStart = 0 := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    rw [postprocess_lowStart_count]
    exact dispatch_no_low_before_simpleFillUp hε frozen dense low notGood choice found


end BinStretching.Starting
