module

public import BinStretching.StartingShortInput

/-! # Frozen bins keep their assigned-volume guarantee throughout the run -/

@[expose] public section

namespace BinStretching.Starting

def FrozenInvariant {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ b, s.tag b = .frozen → 14 + 2 * ε < s.assigned b

theorem initial_frozen (ε : ℝ) (m : ℕ) : FrozenInvariant ε (initial m) := by
  intro b impossible; simp [initial] at impossible

theorem frozen_relabel {m : ℕ} {ε : ℝ} {s : State m} (before : FrozenInvariant ε s)
    (tags : Partition m) (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) :
    FrozenInvariant ε (relabel s tags) := by
  intro b frozen
  rcases changes b with eq | ⟨eq, _⟩
  · exact before b (eq.trans frozen)
  · change tags b = .frozen at frozen
    rw [eq] at frozen; contradiction

theorem frozen_admitQuarter {m : ℕ} {ε : ℝ} {s : State m} (before : FrozenInvariant ε s) (b : Fin m) :
    FrozenInvariant ε (admitQuarter s b) := by
  unfold admitQuarter
  split_ifs with transfer
  · exact frozen_relabel before _ (transfer_relabels s.tag b transfer.1)
  · exact before

theorem frozen_normalizeState {m : ℕ} {ε : ℝ} {s : State m} (before : FrozenInvariant ε s) :
    FrozenInvariant ε (normalizeState s) :=
  frozen_relabel before _ (normalizeState_run s).relabels

theorem frozen_swapped {m : ℕ} {ε : ℝ} {s : State m} (before : FrozenInvariant ε s)
    {a b : Fin m} (data : SwapData ε s a b) : FrozenInvariant ε (swapped data) := by
  intro i frozen
  by_cases second : i = b
  · subst i; exact swapped_frozen_volume data
  by_cases first : i = a
  · subst i; simp [swapped, second] at frozen
  · simp only [swapped, Function.update_of_ne second, Function.update_of_ne first] at frozen ⊢
    exact before i frozen

theorem frozen_finishSwap {m : ℕ} {ε : ℝ} {s : State m} (before : FrozenInvariant ε s) (a : Fin m) :
    FrozenInvariant ε (finishSwap ε s a) := by
  unfold finishSwap
  split_ifs
  · exact frozen_swapped before _
  · exact before

theorem frozen_postprocess {m : ℕ} {ε : ℝ} {s : State m} (before : FrozenInvariant ε s) (choice : Choice m) :
    FrozenInvariant ε (postprocess ε s choice) := by
  classical
  unfold postprocess
  split_ifs with existing
  · exact frozen_normalizeState before
  ·
    have normalized := frozen_normalizeState (frozen_admitQuarter before choice.bin)
    unfold postprocessNew
    split_ifs
    · exact frozen_finishSwap normalized choice.bin
    · exact normalized

theorem dispatch_not_frozen {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (chosen : dispatch ε s x = some choice) : choice.target ≠ .frozen := by
  obtain ⟨query, member, found⟩ := runQueries_member _ _ _ _ _ chosen
  have target := (runQuery_spec ε s x query choice found).2.2.1
  have source := (runQuery_spec ε s x query choice found).2.1
  simp only [List.mem_append] at member
  rcases member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at target source
    all_goals rw [target]
    all_goals cases tag : s.tag choice.bin <;> simp_all [Tag.availableComplete, completionTarget]
    all_goals split_ifs <;> decide
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at second
      rcases second with rfl | rfl | rfl
      · dsimp only at target; split_ifs at target <;> simp_all
      · simp_all
      · simp_all
    · split_ifs at second <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at second
      · subst query; simp_all
      · rcases second with rfl | rfl <;> simp_all
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at second
      rcases second with rfl | rfl | rfl <;> simp_all
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at second
      rcases second with rfl | rfl | rfl
      · dsimp only at target; split_ifs at target <;> simp_all
      · simp_all
      · simp_all
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at second
      subst query; simp_all
    · simp at second
    · simp at second

theorem frozen_advance {m : ℕ} {ε x : ℝ} {s t : State m} (before : FrozenInvariant ε s)
    (step : advance ε s x = some t) : FrozenInvariant ε t := by
  unfold advance at step
  cases chosen : dispatch ε s x with
  | none => simp [chosen] at step
  | some choice =>
    simp only [chosen, Option.map_some, Option.some.injEq] at step
    subst t
    apply frozen_postprocess
    intro b frozen
    by_cases same : b = choice.bin
    · subst b
      exact False.elim (dispatch_not_frozen chosen (by simpa [put] using frozen))
    · simp only [put, Function.update_of_ne same] at frozen ⊢
      exact before b frozen

theorem frozen_run {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ} (before : FrozenInvariant ε s)
    (execution : run ε s input = some t) : FrozenInvariant ε t := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact before
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact ih (frozen_advance before step) execution

theorem Result.frozen_volume {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) :
    FrozenInvariant ε result.final := frozen_run (initial_frozen ε m) result.trace.run

end BinStretching.Starting
