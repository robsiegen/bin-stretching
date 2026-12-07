module

public import BinStretching.StartingLateComplete

/-! # Earlier complete bins persist and certify late-arrival First Fit switches -/

@[expose] public section

namespace BinStretching.Starting

theorem swapped_complete_bin {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (data : SwapData ε s a b) (i : Fin m) :
    ((swapped data).tag i).completeBin = (s.tag i).completeBin := by
  by_cases second : i = b
  · subst i; simp [swapped, data.secondTag, Tag.completeBin]
  · by_cases first : i = a
    · subst i; simp [swapped, second, data.firstTag, Tag.completeBin]
    · simp [swapped, first, second]

theorem postprocess_complete_bin {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m)
    (b : Fin m) (complete : (s.tag b).completeBin = true) :
    ((postprocess ε s choice).tag b).completeBin = true := by
  have normalized (t : State m) (old : (t.tag b).completeBin = true) :
      ((normalizeState t).tag b).completeBin = true := ((normalizeState_run t).relabels b).complete_mono old
  have admitted : ((admitQuarter s choice.bin).tag b).completeBin = true := by
    unfold admitQuarter
    split_ifs with guard
    · exact (transfer_relabels s.tag choice.bin guard.1 b).complete_mono complete
    · exact complete
  unfold postprocess
  split_ifs
  · exact normalized s complete
  · unfold postprocessNew
    dsimp only
    split_ifs
    · unfold finishSwap
      split_ifs
      · rw [swapped_complete_bin]; exact normalized _ admitted
      · exact normalized _ admitted
    · exact normalized _ admitted

theorem advance_complete_bin {m : ℕ} {ε x : ℝ} {s t : State m}
    (step : advance ε s x = some t) (b : Fin m) (complete : (s.tag b).completeBin = true) :
    (t.tag b).completeBin = true := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    apply postprocess_complete_bin
    by_cases same : b = choice.bin
    · subst b; simp [put, dispatch_complete_stays choice found complete, complete]
    · simpa only [put, Function.update_of_ne same] using complete

theorem run_complete_bin {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (execution : run ε s input = some t) (b : Fin m) (complete : (s.tag b).completeBin = true) :
    (t.tag b).completeBin = true := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact complete
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact ih execution (advance_complete_bin step b complete)

theorem Result.firstFitGood_of_opened_late {m : ℕ} {ε x : ℝ} {past input : List ℝ}
    (before : Result m ε past) (after : Result m ε input) (hε : Admissible ε)
    (dense : DenseComplete ε before.final) (arrivals : List ℝ)
    (execution : run ε before.final arrivals = some after.final) (small : x ≤ 5 + ε)
    (choice : Choice m) (found : dispatch ε after.final x = some choice)
    (complete : choice.rule = .complete) (new : before.final.tag choice.bin = .empty) :
    FirstFitGood ε after.final := by
  apply after.firstFitGood_of_late_small hε small choice found complete (selected before.final.tag Tag.completeBin)
  · rw [selected_card]; exact dense
  · intro b member
    exact run_complete_bin execution b (by simpa [selected] using member)
  · intro b member
    have oldComplete : (before.final.tag b).completeBin = true := by simpa [selected] using member
    have oldMember : b ∈ before.final.order := (before.history.used b).mpr (by
      intro empty; simp [empty, Tag.completeBin] at oldComplete)
    have newMember : choice.bin ∉ before.final.order := by
      intro used; exact (before.history.used choice.bin).mp used new
    exact run_old_before_new execution b choice.bin oldMember newMember

end BinStretching.Starting
