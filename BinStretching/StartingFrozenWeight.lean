module

public import BinStretching.StartingTopSources

/-! # Frozen bins keep at least four units of top weight throughout the run -/

@[expose] public section

namespace BinStretching.Starting

def FrozenTopInvariant {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ b, s.tag b = .frozen → 4 ≤ ((s.virtual b).map (topWeight ε)).sum

theorem initial_frozenTop (ε : ℝ) (m : ℕ) : FrozenTopInvariant ε (initial m) := by
  intro b impossible; simp [initial] at impossible

theorem frozenTop_relabel {m : ℕ} {ε : ℝ} {s : State m} (before : FrozenTopInvariant ε s)
    (tags : Partition m) (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) :
    FrozenTopInvariant ε (relabel s tags) := by
  intro b frozen
  rcases changes b with eq | ⟨eq, _⟩
  · exact before b (eq.trans frozen)
  · change tags b = .frozen at frozen
    rw [eq] at frozen; contradiction

theorem frozenTop_admitQuarter {m : ℕ} {ε : ℝ} {s : State m} (before : FrozenTopInvariant ε s) (b : Fin m) :
    FrozenTopInvariant ε (admitQuarter s b) := by
  unfold admitQuarter
  split_ifs with transfer
  · exact frozenTop_relabel before _ (transfer_relabels s.tag b transfer.1)
  · exact before

theorem frozenTop_normalizeState {m : ℕ} {ε : ℝ} {s : State m} (before : FrozenTopInvariant ε s) :
    FrozenTopInvariant ε (normalizeState s) :=
  frozenTop_relabel before _ (normalizeState_run s).relabels

theorem frozenTop_swapped {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε) (before : FrozenTopInvariant ε s)
    {a b : Fin m} (data : SwapData ε s a b) : FrozenTopInvariant ε (swapped data) := by
  intro i frozen
  by_cases second : i = b
  · subst i
    have big := topWeight_dominant hε data.bigSize.1
    have quarter := topWeight_positive data.quarterSize.1
    simp only [swapped, Function.update_self, List.map_cons, List.sum_cons]
    omega
  by_cases first : i = a
  · subst i; simp [swapped, second] at frozen
  · simp only [swapped, Function.update_of_ne second, Function.update_of_ne first] at frozen ⊢
    exact before i frozen

theorem frozenTop_finishSwap {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε) (before : FrozenTopInvariant ε s) (a : Fin m) :
    FrozenTopInvariant ε (finishSwap ε s a) := by
  unfold finishSwap
  split_ifs
  · exact frozenTop_swapped hε before _
  · exact before

theorem frozenTop_postprocess {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε) (before : FrozenTopInvariant ε s) (choice : Choice m) :
    FrozenTopInvariant ε (postprocess ε s choice) := by
  classical
  unfold postprocess
  split_ifs with existing
  · exact frozenTop_normalizeState before
  ·
    have normalized := frozenTop_normalizeState (frozenTop_admitQuarter before choice.bin)
    unfold postprocessNew
    split_ifs
    · exact frozenTop_finishSwap hε normalized choice.bin
    · exact normalized

theorem frozenTop_advance {m : ℕ} {ε x : ℝ} {s t : State m} (hε : Admissible ε) (before : FrozenTopInvariant ε s)
    (step : advance ε s x = some t) : FrozenTopInvariant ε t := by
  unfold advance at step
  cases chosen : dispatch ε s x with
  | none => simp [chosen] at step
  | some choice =>
    simp only [chosen, Option.map_some, Option.some.injEq] at step
    subst t
    apply frozenTop_postprocess hε
    intro b frozen
    by_cases same : b = choice.bin
    · subst b
      exact False.elim (dispatch_not_frozen chosen (by simpa [put] using frozen))
    · simp only [put, Function.update_of_ne same] at frozen ⊢
      exact before b frozen

theorem frozenTop_run {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ} (hε : Admissible ε) (before : FrozenTopInvariant ε s)
    (execution : run ε s input = some t) : FrozenTopInvariant ε t := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact before
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact ih (frozenTop_advance hε before step) execution

theorem Result.frozen_top_weight {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) :
    FrozenTopInvariant ε result.final := frozenTop_run hε (initial_frozenTop ε m) result.trace.run

end BinStretching.Starting
