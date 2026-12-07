module

public import BinStretching.StartingTerminalCases

/-! # The number of complete bins never decreases -/

@[expose] public section

namespace BinStretching.Starting

theorem count_mono {m : ℕ} (before after : Partition m) (p : Tag → Bool)
    (preserved : ∀ b, p (before b) = true → p (after b) = true) : count before p ≤ count after p := by
  apply Finset.sum_le_sum
  intro b _
  by_cases old : p (before b) = true
  · simp [old, preserved b old]
  · simp [Bool.eq_false_iff.mpr old]

theorem CompletionRelabel.complete_mono {a b : Tag} (change : CompletionRelabel a b)
    (complete : a.completeBin = true) : b.completeBin = true := by
  rcases change with rfl | ⟨rfl, _⟩
  · exact complete
  · rfl

theorem relabel_complete_count {m : ℕ} (s : State m) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) :
    count s.tag Tag.completeBin ≤ count (relabel s tags).tag Tag.completeBin :=
  count_mono s.tag tags Tag.completeBin (fun b complete => (changes b).complete_mono complete)

theorem normalizeState_complete_count {m : ℕ} (s : State m) :
    count s.tag Tag.completeBin ≤ count (normalizeState s).tag Tag.completeBin :=
  relabel_complete_count s _ (normalizeState_run s).relabels

theorem admitQuarter_complete_count {m : ℕ} (s : State m) (b : Fin m) :
    count s.tag Tag.completeBin ≤ count (admitQuarter s b).tag Tag.completeBin := by
  unfold admitQuarter
  split_ifs with guard
  · exact relabel_complete_count s _ (transfer_relabels s.tag b guard.1)
  · rfl

theorem finishSwap_complete_count {m : ℕ} (ε : ℝ) (s : State m) (a : Fin m) :
    count (finishSwap ε s a).tag Tag.completeBin = count s.tag Tag.completeBin := by
  unfold finishSwap
  split_ifs
  · exact swapped_count _ Tag.completeBin rfl rfl
  · rfl

theorem postprocess_complete_count {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) :
    count s.tag Tag.completeBin ≤ count (postprocess ε s choice).tag Tag.completeBin := by
  classical
  unfold postprocess
  split_ifs
  · exact normalizeState_complete_count s
  · have bound := (admitQuarter_complete_count s choice.bin).trans (normalizeState_complete_count _)
    unfold postprocessNew
    split_ifs
    · rw [finishSwap_complete_count]; exact bound
    · exact bound

theorem dispatch_complete_stays {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice)
    (complete : (s.tag choice.bin).completeBin = true) : choice.target = s.tag choice.bin := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  obtain ⟨_, eligible, target, _⟩ := runQuery_spec ε s x query choice selected
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at target eligible
    all_goals cases tag : s.tag choice.bin <;> simp_all [Tag.completeBin, canComplete]
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at target eligible
    all_goals cases tag : s.tag choice.bin <;> simp_all [Tag.completeBin]

theorem dispatch_complete_count {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    count s.tag Tag.completeBin ≤ count (put s choice.bin x choice.target).tag Tag.completeBin := by
  apply count_mono
  intro b complete
  by_cases same : b = choice.bin
  · subst b; simp [put, dispatch_complete_stays choice found complete, complete]
  · simpa only [put, Function.update_of_ne same] using complete

theorem advance_complete_count {m : ℕ} {ε x : ℝ} {s t : State m} (step : advance ε s x = some t) :
    count s.tag Tag.completeBin ≤ count t.tag Tag.completeBin := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact (dispatch_complete_count choice found).trans (postprocess_complete_count _ _ _)

theorem run_complete_count {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (execution : run ε s input = some t) : count s.tag Tag.completeBin ≤ count t.tag Tag.completeBin := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; rfl
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact (advance_complete_count step).trans (ih execution)

end BinStretching.Starting
