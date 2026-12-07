module

public import BinStretching.StartingQuarterDispatch
public import BinStretching.StartingPostprocessCounts
public import BinStretching.StartingSwapTrigger

/-! # The quarter-balance invariant for complete starting-phase steps

An immediate swap cancels the newly opened quarter bin. Its net quarter
counts agree with the state before that arrival, rather than forming an
unconditionally permitted standalone quarter-count transfer.
-/

@[expose] public section

namespace BinStretching.Starting

theorem Match.canMatch {m : ℕ} {s : Partition m} {a b c : Fin m} (matched : Match s a b c) : CanMatch s := by
  have big := matched.counts (· == Tag.quarterBig)
  have pair := count_positive s (· == Tag.quarterTwoFive) c (by simp [matched.pair])
  simp at big
  unfold CanMatch tagCount
  constructor <;> omega

theorem Normalization.eq_of_normalized {m : ℕ} {s t : Partition m} (run : Normalization s t)
    (before : Normalized s) : t = s := by
  cases run with
  | refl => rfl
  | matching a b c matched eq later => exact False.elim (before.1 matched.canMatch)
  | transfer noMatch b member excess later => exact False.elim (not_lt_of_ge before.2 excess)

theorem normalizeState_eq {m : ℕ} {s : State m} (before : Normalized s.tag) : normalizeState s = s := by
  have eq := (normalizeState_run s).eq_of_normalized before
  change relabel s (normalizeState s).tag = s
  rw [eq]
  cases s; rfl

theorem put_newQuarter_normalized {m : ℕ} {s : State m} (before : Normalized s.tag)
    (a : Fin m) (x : ℝ) (empty : s.tag a = .empty) : Normalized (put s a x .quarterOne).tag := by
  have big := count_update s.tag (· == Tag.quarterBig) a .quarterOne
  have pair := count_update s.tag (· == Tag.quarterTwoFive) a .quarterOne
  have five := count_update s.tag (· == Tag.quarterOneFive) a .quarterOne
  have q2 := count_update s.tag Tag.q2 a .quarterOne
  simp [empty, Tag.q2] at big pair five q2
  simp only [Normalized, CanMatch, tagCount, quarterCounts] at before ⊢
  simpa only [put, big, pair, five, q2] using before

theorem swapped_newQuarter_counts {m : ℕ} {ε x : ℝ} {s : State m} {a b : Fin m}
    (empty : s.tag a = .empty) (data : SwapData ε (put s a x .quarterOne) a b) :
    quarterCounts (swapped data).tag = quarterCounts s.tag := by
  have different := data.distinct
  have source : s.tag b = .complete := by
    simpa only [put, Function.update_of_ne different.symm] using data.secondTag
  have first := quarterCounts_stable s.tag a .small (by simp [sameQuarterRole, empty, Tag.q1, Tag.q2])
  have second := quarterCounts_stable (Function.update s.tag a .small) b .frozen
    (by simp [sameQuarterRole, Function.update_of_ne different.symm, source, Tag.q1, Tag.q2])
  change quarterCounts (Function.update (Function.update (Function.update s.tag a .quarterOne) a .small) b .frozen) = _
  rw [Function.update_idem, second, first]

theorem dispatch_postprocess_balanced {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (middle : MiddleInvariant s.tag)
    (balanced : (quarterCounts s.tag).Balanced) (normalized : Normalized s.tag)
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    (quarterCounts (postprocess ε (put s choice.bin x choice.target) choice).tag).Balanced := by
  classical
  unfold postprocess
  split_ifs with existing
  · exact (normalizeState_run _).preserves ((dispatch_quarterStep ready hε middle choice found).preserves balanced)
  ·
    classical
    have placed := (dispatch_quarterStep ready hε middle choice found).preserves balanced
    have admitted := (admitQuarter_run (put s choice.bin x choice.target) choice.bin).preserves placed
    have cleaned := (normalizeState_run (admitQuarter (put s choice.bin x choice.target) choice.bin)).preserves admitted
    by_cases quarter : choice.rule = .quarterEmpty
    · obtain ⟨_, empty, target, _⟩ := dispatch_quarterEmpty choice found quarter
      have noAdmission : admitQuarter (put s choice.bin x .quarterOne) choice.bin = put s choice.bin x .quarterOne :=
        admitQuarter_unchanged _ _ (by simp [put])
      have noCleanup := normalizeState_eq (put_newQuarter_normalized normalized choice.bin x empty)
      simp only [postprocessNew, quarter, ite_true, target, noAdmission, noCleanup]
      unfold finishSwap
      split_ifs with available
      · rw [swapped_newQuarter_counts empty]
        exact balanced
      · simpa only [target] using placed
    · simpa only [postprocessNew, quarter, ite_false] using cleaned

end BinStretching.Starting
