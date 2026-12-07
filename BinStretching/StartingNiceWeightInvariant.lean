module

public import BinStretching.StartingNiceWeightSupport

/-! # Nice-bin weight support holds throughout the concrete driver -/

@[expose] public section

namespace BinStretching.Starting

theorem admitQuarter_niceWeightSupport {m : ℕ} {ε : ℝ} {s : State m}
    (before : NiceWeightSupport ε s) (b : Fin m) : NiceWeightSupport ε (admitQuarter s b) := by
  classical
  unfold admitQuarter
  split_ifs with transfer
  · exact relabel_niceWeightSupport before _ (transfer_relabels s.tag b transfer.1)
  · exact before

theorem normalizeState_niceWeightSupport {m : ℕ} {ε : ℝ} {s : State m}
    (before : NiceWeightSupport ε s) : NiceWeightSupport ε (normalizeState s) :=
  relabel_niceWeightSupport before _ (normalizeState_run s).relabels

theorem finishSwap_niceWeightSupport {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (before : NiceWeightSupport ε s) (a : Fin m) : NiceWeightSupport ε (finishSwap ε s a) := by
  classical
  unfold finishSwap
  split_ifs
  · exact swapped_niceWeightSupport hε before _
  · exact before

theorem postprocess_niceWeightSupport {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (before : NiceWeightSupport ε s) (choice : Choice m) :
    NiceWeightSupport ε (postprocess ε s choice) := by
  classical
  unfold postprocess
  split_ifs
  · exact normalizeState_niceWeightSupport before
  · have normalized := normalizeState_niceWeightSupport (admitQuarter_niceWeightSupport before choice.bin)
    unfold postprocessNew
    split_ifs
    · exact finishSwap_niceWeightSupport hε normalized choice.bin
    · exact normalized

theorem advance_niceWeightSupport {m : ℕ} {ε x : ℝ} {s t : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (before : NiceWeightSupport ε s)
    (step : advance ε s x = some t) : NiceWeightSupport ε t := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact postprocess_niceWeightSupport hε (dispatch_niceWeightSupport hε contents before choice found) choice

theorem run_niceWeightSupport {m : ℕ} {ε : ℝ} {past : List ℝ} {s t : State m}
    (ready : Ready ε past s) (hε : Admissible ε) (before : NiceWeightSupport ε s)
    (input : List ℝ) (nonneg : ∀ x ∈ input, 0 ≤ x) (execution : run ε s input = some t) :
    NiceWeightSupport ε t := by
  induction input generalizing past s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact before
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact ih (advance_ready ready hε (nonneg x (by simp)) step)
        (advance_niceWeightSupport hε ready.contents before step)
        (fun y member => nonneg y (List.mem_cons_of_mem _ member)) execution

theorem initial_niceWeightSupport (ε : ℝ) (m : ℕ) : NiceWeightSupport ε (initial m) := by
  right; right; simp [initial, tagCount, count]

theorem Result.nice_weight_support {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) : NiceWeightSupport ε result.final :=
  run_niceWeightSupport (initial_ready hε m) hε (initial_niceWeightSupport ε m)
    result.consumed result.consumed_nonneg result.trace.run

end BinStretching.Starting
