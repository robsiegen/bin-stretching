module

public import BinStretching.StartingDominantOpening

/-! # Late complete bins preserve their contents and assigned volume -/

@[expose] public section

namespace BinStretching.Starting

theorem DenseComplete.run {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (before : DenseComplete ε s) (execution : run ε s input = some t) : DenseComplete ε t := by
  have counts : (count s.tag Tag.completeBin : ℝ) ≤ count t.tag Tag.completeBin := by
    exact_mod_cast run_complete_count execution
  exact before.trans counts

theorem postprocess_no_swap_data {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m)
    (noSwap : choice.rule ≠ .quarterEmpty) :
    (postprocess ε s choice).virtual = s.virtual ∧ (postprocess ε s choice).assigned = s.assigned := by
  unfold postprocess
  split_ifs
  · exact ⟨rfl, rfl⟩
  · simp only [postprocessNew, noSwap, ite_false]
    change (admitQuarter s choice.bin).virtual = s.virtual ∧ (admitQuarter s choice.bin).assigned = s.assigned
    unfold admitQuarter
    split_ifs <;> exact ⟨rfl, rfl⟩

theorem postprocess_complete_tag_no_swap {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m)
    (noSwap : choice.rule ≠ .quarterEmpty) (b : Fin m) (complete : s.tag b = .complete) :
    (postprocess ε s choice).tag b = .complete := by
  have normalized (t : State m) (old : t.tag b = .complete) : (normalizeState t).tag b = .complete := by
    rw [normalizeState_rigid t b (by simp [old]) (by simp [old]) (by simp [old]), old]
  have admitted : (admitQuarter s choice.bin).tag b = .complete := by
    have relabels : CompletionRelabel (s.tag b) ((admitQuarter s choice.bin).tag b) := by
      unfold admitQuarter
      split_ifs with guard
      · exact transfer_relabels s.tag choice.bin guard.1 b
      · exact Or.inl rfl
    rw [relabels.rigid (by simp [complete]) (by simp [complete]) (by simp [complete]), complete]
  unfold postprocess
  split_ifs
  · exact normalized s complete
  · simp only [postprocessNew, noSwap, ite_false]
    exact normalized _ admitted

theorem Result.late_complete_data_unchanged {m : ℕ} {ε x : ℝ} {past input : List ℝ}
    (before : Result m ε past) (after : Result m ε input) (hε : Admissible ε)
    (dense : DenseComplete ε before.final) (arrivals : List ℝ)
    (execution : run ε before.final arrivals = some after.final)
    (notFirstFit : ¬FirstFitGood ε after.final) (t : State m)
    (step : advance ε after.final x = some t)
    (noSix : ∀ i, ((t.virtual i).map (bigWeight ε)).sum < 6)
    (b : Fin m) (new : before.final.tag b = .empty) (complete : after.final.tag b = .complete) :
    t.tag b = .complete ∧ t.virtual b = after.final.virtual b ∧ t.assigned b = after.final.assigned b := by
  unfold advance at step
  cases found : dispatch ε after.final x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    have distinct := before.late_complete_not_selected after hε dense arrivals execution notFirstFit choice found noSix b new
      (by simp [complete, Tag.completeBin])
    have noSwap : choice.rule ≠ .quarterEmpty := by
      intro quarter
      have reset : choice.rule.resetsVolume = true := by simp [quarter, Rule.resetsVolume]
      exact notFirstFit (dispatch_reset_simpleFillUp hε after.frozen_volume (dense.run execution) choice found reset).firstFitGood
    have placed : (put after.final choice.bin x choice.target).tag b = .complete := by
      simpa only [put, Function.update_of_ne (Ne.symm distinct)] using complete
    refine ⟨postprocess_complete_tag_no_swap ε _ choice noSwap b placed, ?_, ?_⟩
    · rw [(postprocess_no_swap_data ε _ choice noSwap).1]
      simp only [put, Function.update_of_ne (Ne.symm distinct)]
    · rw [(postprocess_no_swap_data ε _ choice noSwap).2]
      simp only [put, Function.update_of_ne (Ne.symm distinct)]


end BinStretching.Starting
