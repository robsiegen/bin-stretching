module

public import BinStretching.StartingNiceExclusion

/-! # No new singleton nice bin can appear without a nice arrival -/

@[expose] public section

namespace BinStretching.Starting

theorem dispatch_niceOne_arrival {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice) (targetNice : choice.target = .niceOne) :
    classify ε x = .nice := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  obtain ⟨_, eligible, target, _⟩ := runQuery_spec ε s x query choice selected
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at eligible target
    all_goals cases tag : s.tag choice.bin <;> simp_all [Tag.availableComplete, completionTarget]
    all_goals split_ifs at targetNice
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try exact rfl
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at target
    all_goals try (split_ifs at target)
    all_goals simp_all

theorem postprocess_niceOne_count {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) :
    tagCount (postprocess ε s choice).tag .niceOne = tagCount s.tag .niceOne := by
  have normal (t : State m) : tagCount (normalizeState t).tag .niceOne = tagCount t.tag .niceOne := by
    apply (count_congr t.tag (normalizeState t).tag (· == Tag.niceOne) ?_).symm
    intro b
    rcases (normalizeState_run t).relabels b with eq | ⟨eq, old | old | old⟩
    · rw [eq]
    all_goals simp [eq, old]
  unfold postprocess
  split_ifs
  · exact normal s
  · unfold postprocessNew
    dsimp only
    split_ifs
    · rw [show tagCount (finishSwap ε (normalizeState (admitQuarter s choice.bin)) choice.bin).tag .niceOne =
          tagCount (normalizeState (admitQuarter s choice.bin)).tag .niceOne from
          finishSwap_count_preserved ε _ _ (· == Tag.niceOne) rfl rfl,
        normal, show tagCount (admitQuarter s choice.bin).tag .niceOne = tagCount s.tag .niceOne from
          admitQuarter_count_preserved s choice.bin (· == Tag.niceOne) rfl]
    · rw [normal, show tagCount (admitQuarter s choice.bin).tag .niceOne = tagCount s.tag .niceOne from
        admitQuarter_count_preserved s choice.bin (· == Tag.niceOne) rfl]

theorem advance_no_niceOne {m : ℕ} {ε x : ℝ} {s t : State m}
    (none : tagCount s.tag .niceOne = 0) (notNice : classify ε x ≠ .nice)
    (step : advance ε s x = some t) : tagCount t.tag .niceOne = 0 := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    rw [postprocess_niceOne_count]
    apply (tagCount_zero_iff _ _).mpr
    intro b tag
    by_cases same : b = choice.bin
    · subst b
      have target : choice.target = .niceOne := by simpa only [put, Function.update_self] using tag
      exact notNice (dispatch_niceOne_arrival choice found target)
    · have old : s.tag b = .niceOne := by simpa only [put, Function.update_of_ne same] using tag
      exact (tagCount_zero_iff _ _).mp none b old

theorem run_no_niceOne {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (none : tagCount s.tag .niceOne = 0) (notNice : ∀ x ∈ input, classify ε x ≠ .nice)
    (execution : run ε s input = some t) : tagCount t.tag .niceOne = 0 := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact none
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact ih (advance_no_niceOne none (notNice x (by simp)) step)
        (fun y member => notNice y (List.mem_cons_of_mem _ member)) execution

end BinStretching.Starting
