module

public import BinStretching.StartingHandoff

/-! # Assigned capacity on bins that remain available after the starting phase -/

@[expose] public section

namespace BinStretching.Starting

def ActiveCapacity {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ b, s.tag b ≠ .frozen → s.assigned b ≤ 18 - 2 * ε

theorem activeCapacity_relabel {m : ℕ} {ε : ℝ} {s : State m}
    (before : ActiveCapacity ε s) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) :
    ActiveCapacity ε (relabel s tags) := by
  intro b active
  apply before b
  intro frozen
  rcases changes b with eq | ⟨eq, complete⟩
  · exact active (eq.symm.trans frozen)
  · simp [frozen] at complete

theorem activeCapacity_admitQuarter {m : ℕ} {ε : ℝ} {s : State m}
    (before : ActiveCapacity ε s) (b : Fin m) : ActiveCapacity ε (admitQuarter s b) := by
  unfold admitQuarter
  split_ifs with transfer
  · exact activeCapacity_relabel before _ (transfer_relabels s.tag b transfer.1)
  · exact before

theorem activeCapacity_normalizeState {m : ℕ} {ε : ℝ} {s : State m}
    (before : ActiveCapacity ε s) : ActiveCapacity ε (normalizeState s) :=
  activeCapacity_relabel before _ (normalizeState_run s).relabels

theorem activeCapacity_swapped {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (hε : Admissible ε) (before : ActiveCapacity ε s) (data : SwapData ε s a b) :
    ActiveCapacity ε (swapped data) := by
  intro i active
  by_cases second : i = b
  · subst i; simp [swapped] at active
  by_cases first : i = a
  · subst i
    simp only [swapped, Function.update_of_ne second, Function.update_self]
    linarith [hε.1]
  · simp only [swapped, Function.update_of_ne second, Function.update_of_ne first] at active ⊢
    exact before i active

theorem activeCapacity_finishSwap {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (before : ActiveCapacity ε s) (a : Fin m) :
    ActiveCapacity ε (finishSwap ε s a) := by
  unfold finishSwap
  split_ifs
  · exact activeCapacity_swapped hε before _
  · exact before

theorem activeCapacity_postprocess {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (before : ActiveCapacity ε s) (choice : Choice m) :
    ActiveCapacity ε (postprocess ε s choice) := by
  classical
  unfold postprocess
  split_ifs
  · exact activeCapacity_normalizeState before
  · have normalized := activeCapacity_normalizeState (activeCapacity_admitQuarter before choice.bin)
    unfold postprocessNew
    split_ifs
    · exact activeCapacity_finishSwap hε normalized _
    · exact normalized

theorem activeCapacity_advance {m : ℕ} {ε x : ℝ} {s t : State m}
    (hε : Admissible ε) (before : ActiveCapacity ε s) (step : advance ε s x = some t) :
    ActiveCapacity ε t := by
  unfold advance at step
  cases chosen : dispatch ε s x with
  | none => simp [chosen] at step
  | some choice =>
    simp only [chosen, Option.map_some, Option.some.injEq] at step
    subst t
    apply activeCapacity_postprocess hε
    intro b active
    by_cases same : b = choice.bin
    · subst b
      simpa only [put, Function.update_self] using (dispatch_safe ε s x choice chosen).2
    · simp only [put, Function.update_of_ne same] at active ⊢
      exact before b active

theorem activeCapacity_run {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (hε : Admissible ε) (before : ActiveCapacity ε s) (execution : run ε s input = some t) :
    ActiveCapacity ε t := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact before
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact ih (activeCapacity_advance hε before step) execution

theorem Result.active_capacity {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) : ActiveCapacity ε result.final := by
  apply activeCapacity_run hε _ result.trace.run
  intro b _
  change 0 ≤ 18 - 2 * ε
  linarith [hε.2]

end BinStretching.Starting
