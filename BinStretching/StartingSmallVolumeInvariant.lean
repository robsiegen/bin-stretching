module

public import BinStretching.StartingSmallVolumeFacts

/-! # The assigned small-volume certificate holds throughout actual runs -/

@[expose] public section

namespace BinStretching.Starting

theorem relabel_smallVolume {m : ℕ} {ε : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) :
    SmallVolumeInvariant ε (relabel s tags) := by
  intro b small
  exact before b ((changes b).small.trans small)

theorem admitQuarter_smallVolume {m : ℕ} {ε : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) (b : Fin m) :
    SmallVolumeInvariant ε (admitQuarter s b) := by
  unfold admitQuarter
  split_ifs with transfer
  · exact relabel_smallVolume before _ (transfer_relabels s.tag b transfer.1)
  · exact before

theorem normalizeState_smallVolume {m : ℕ} {ε : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) : SmallVolumeInvariant ε (normalizeState s) :=
  relabel_smallVolume before _ (normalizeState_run s).relabels

theorem swapped_smallVolume {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (data : SwapData ε s a b) (before : SmallVolumeInvariant ε s) :
    SmallVolumeInvariant ε (swapped data) := by
  intro i small
  by_cases second : i = b
  · subst i
    simp [swapped, Tag.smallBin] at small
  by_cases first : i = a
  · subst i
    simp only [swapped, Function.update_of_ne second, Function.update_self,
      data.smallContents.smallPart_eq]
    have bound := min_le_left (4 - 4 * ε) data.chosen.sum
    linarith
  · simp only [swapped, Function.update_of_ne second, Function.update_of_ne first] at small ⊢
    exact before i small

theorem finishSwap_smallVolume {m : ℕ} {ε : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) (a : Fin m) :
    SmallVolumeInvariant ε (finishSwap ε s a) := by
  unfold finishSwap
  split_ifs
  · exact swapped_smallVolume _ before
  · exact before

theorem postprocess_smallVolume {m : ℕ} {ε : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) (choice : Choice m) :
    SmallVolumeInvariant ε (postprocess ε s choice) := by
  classical
  unfold postprocess
  split_ifs
  · exact normalizeState_smallVolume before
  · have normalized := normalizeState_smallVolume (admitQuarter_smallVolume before choice.bin)
    unfold postprocessNew
    split_ifs
    · exact finishSwap_smallVolume normalized choice.bin
    · exact normalized

theorem advance_smallVolume {m : ℕ} {ε x : ℝ} {s t : State m}
    (hε : Admissible ε) (before : SmallVolumeInvariant ε s) (exactBins : ExactBins s)
    (nonneg : 0 ≤ x) (step : advance ε s x = some t) : SmallVolumeInvariant ε t := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact postprocess_smallVolume (dispatch_smallVolume hε before exactBins nonneg choice found) choice

theorem run_smallVolume {m : ℕ} {ε : ℝ} {s t : State m}
    (hε : Admissible ε) (before : SmallVolumeInvariant ε s) (exactBins : ExactBins s)
    (input : List ℝ) (nonneg : ∀ x ∈ input, 0 ≤ x) (execution : run ε s input = some t) :
    SmallVolumeInvariant ε t := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact before
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact ih (advance_smallVolume hε before exactBins (nonneg x (by simp)) step)
        (advance_exact exactBins step)
        (fun y member => nonneg y (List.mem_cons_of_mem _ member)) execution

theorem Result.small_volume_invariant {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) : SmallVolumeInvariant ε result.final :=
  run_smallVolume hε (initial_smallVolume ε m) (initial_exact m)
    result.consumed result.consumed_nonneg result.trace.run

end BinStretching.Starting
