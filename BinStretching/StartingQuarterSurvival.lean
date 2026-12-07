module

public import BinStretching.StartingDenseAdmission

/-! # Existing quarter-five bins survive while there are no low or quarter-big bins -/

@[expose] public section

namespace BinStretching.Starting

theorem swapped_quarterFive {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (data : SwapData ε s a b) (i : Fin m) (five : s.tag i = .quarterOneFive) :
    (swapped data).tag i = .quarterOneFive := by
  have first : i ≠ a := by intro same; subst i; rw [data.firstTag] at five; contradiction
  have second : i ≠ b := by intro same; subst i; rw [data.secondTag] at five; contradiction
  simpa only [swapped, Function.update_of_ne first, Function.update_of_ne second] using five

theorem finishSwap_quarterFive {m : ℕ} (ε : ℝ) (s : State m) (a i : Fin m)
    (five : s.tag i = .quarterOneFive) : (finishSwap ε s a).tag i = .quarterOneFive := by
  unfold finishSwap
  split_ifs
  · exact swapped_quarterFive _ i five
  · exact five

theorem dispatch_postprocess_quarterFive {m : ℕ} {ε x : ℝ} {s : State m}
    (before : Normalized s.tag) (noBig : tagCount s.tag .quarterBig = 0)
    (noLow : count s.tag Tag.lowStart = 0)
    (choice : Choice m) (found : dispatch ε s x = some choice)
    (i : Fin m) (five : s.tag i = .quarterOneFive) :
    (postprocess ε (put s choice.bin x choice.target) choice).tag i = .quarterOneFive := by
  classical
  by_cases existing : choice.rule = .complete
  · have target := (dispatch_dense_routing choice found).2.2.2 existing
    have tags : (put s choice.bin x choice.target).tag = s.tag := by simp [put, target]
    have normalized : Normalized (put s choice.bin x choice.target).tag := by rw [tags]; exact before
    simp only [postprocess, existing, ite_true, normalizeState_eq normalized, tags, five]
  · have different : i ≠ choice.bin := by
      intro same
      have complete : (s.tag choice.bin).completeBin = true := by simpa [same, Tag.completeBin] using congrArg Tag.completeBin five
      exact existing ((dispatch_dense_routing choice found).1 complete)
    have placed : (put s choice.bin x choice.target).tag i = .quarterOneFive := by
      simpa only [put, Function.update_of_ne different] using five
    have admitted : (admitQuarter (put s choice.bin x choice.target) choice.bin).tag i = .quarterOneFive := by
      unfold admitQuarter
      split_ifs
      · simpa only [relabel, Function.update_of_ne different] using placed
      · exact placed
    have normalized := normalizeState_eq (dispatch_admitted_normalized before noBig noLow choice found)
    simp only [postprocess, existing, ite_false, postprocessNew, normalized]
    split_ifs
    · exact finishSwap_quarterFive _ _ _ _ admitted
    · exact admitted

theorem advance_quarterFive_survives {m : ℕ} {ε x : ℝ} {s t : State m}
    (before : Normalized s.tag) (noBig : tagCount s.tag .quarterBig = 0)
    (noLow : count s.tag Tag.lowStart = 0) (step : advance ε s x = some t)
    (i : Fin m) (five : s.tag i = .quarterOneFive) : t.tag i = .quarterOneFive := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact dispatch_postprocess_quarterFive before noBig noLow choice found i five

theorem advance_quarterFive_count_mono {m : ℕ} {ε x : ℝ} {s t : State m}
    (before : Normalized s.tag) (noBig : tagCount s.tag .quarterBig = 0)
    (noLow : count s.tag Tag.lowStart = 0) (step : advance ε s x = some t) :
    tagCount s.tag .quarterOneFive ≤ tagCount t.tag .quarterOneFive := by
  apply count_mono
  intro i five
  have member : s.tag i = .quarterOneFive := by simpa using five
  simp [advance_quarterFive_survives before noBig noLow step i member]

end BinStretching.Starting
