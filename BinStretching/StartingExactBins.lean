module

public import BinStretching.StartingHistory

/-! # Quarter and middle-bin contents are physically exact

Virtual swaps affect small or frozen bins only. A surviving quarter-bin
certificate therefore describes actual physical items, not just reassigned
volume. This supplies genuine initial source credit to the fill-up phase.
-/

@[expose] public section

namespace BinStretching.Starting

def Tag.exactContents : Tag → Bool
  | .small | .halfSmall | .complete | .frozen => false
  | _ => true

def ExactBins {m : ℕ} (s : State m) : Prop :=
  ∀ b, (s.tag b).exactContents = true → (s.physical b).Perm (s.virtual b) ∧ s.assigned b = (s.physical b).sum

theorem initial_exact (m : ℕ) : ExactBins (initial m) := by
  intro b _; exact ⟨List.Perm.refl [], rfl⟩

theorem put_exact {m : ℕ} {s : State m} (before : ExactBins s) (b : Fin m) (x : ℝ) (tag : Tag)
    (origin : tag.exactContents = true → (s.tag b).exactContents = true) : ExactBins (put s b x tag) := by
  intro i exactTag
  by_cases same : i = b
  · subst i
    have old := before b (origin (by simpa only [put, Function.update_self] using exactTag))
    simp only [put, Function.update_self]
    exact ⟨old.1.cons x, by simp only [List.sum_cons, old.2]; ring⟩
  · have old := before i (by simpa only [put, Function.update_of_ne same] using exactTag)
    simpa only [put, Function.update_of_ne same] using old

theorem completionTarget_exact_source (kind : ItemKind) (tag : Tag) :
    (completionTarget kind tag).exactContents = true → tag.exactContents = true := by
  cases tag <;> cases kind <;> simp [completionTarget, Tag.exactContents]

theorem stepOne_exact_source {m : ℕ} {ε x : ℝ} {s : State m} (kind : ItemKind)
    (query : Query m) (member : query ∈ stepOneQueries ε s kind x) (choice : Choice m)
    (found : runQuery ε s x query = some choice) :
    choice.target.exactContents = true → (s.tag choice.bin).exactContents = true := by
  have spec := runQuery_spec ε s x query choice found
  have old := spec.2.1
  have target := spec.2.2.1
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [old.2, Tag.exactContents]
  · rw [target]; exact id
  · simp [old.1, Tag.exactContents]
  · rw [target]; exact completionTarget_exact_source _ _
  · simp [old.1, Tag.exactContents]
  · rw [target]; exact completionTarget_exact_source _ _

theorem stepTwo_exact_source {m : ℕ} {ε x : ℝ} {s : State m} (kind : ItemKind)
    (query : Query m) (member : query ∈ stepTwoQueries ε s x kind) (choice : Choice m)
    (found : runQuery ε s x query = some choice) :
    choice.target.exactContents = true → (s.tag choice.bin).exactContents = true := by
  have spec := runQuery_spec ε s x query choice found
  have old := spec.2.1
  have target := spec.2.2.1
  cases kind <;> simp only [stepTwoQueries] at member
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at target; rw [target]; split_ifs <;> simp [Tag.exactContents]
    · rw [target]; simp [Tag.exactContents]
    · rw [target]; simp [Tag.exactContents]
  · split_ifs at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    · subst query; dsimp only at old; simp [old, Tag.exactContents]
    · rcases member with rfl | rfl <;> dsimp only at old <;> simp [old, Tag.exactContents]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at old; simp [old, Tag.exactContents]
    · simp [old.2, Tag.exactContents]
    · dsimp only at old; simp [old, Tag.exactContents]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at target; rw [target]; split_ifs with quarter
      · simp [quarter, Tag.exactContents]
      · simp [Tag.exactContents]
    · rw [target]; simp [Tag.exactContents]
    · dsimp only at old; simp [old, Tag.exactContents]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst query; dsimp only at old; simp [old, Tag.exactContents]
  · simp at member
  · simp at member

theorem dispatch_exact {m : ℕ} {ε x : ℝ} {s : State m} (before : ExactBins s) (choice : Choice m)
    (found : dispatch ε s x = some choice) : ExactBins (put s choice.bin x choice.target) := by
  apply put_exact before
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  rcases List.mem_append.mp member with first | second
  · exact stepOne_exact_source _ query first choice selected
  · exact stepTwo_exact_source _ query second choice selected

theorem CompletionRelabel.exact_source {a b : Tag} (change : CompletionRelabel a b) :
    b.exactContents = true → a.exactContents = true := by
  rcases change with rfl | ⟨rfl, _⟩
  · exact id
  · simp [Tag.exactContents]

theorem relabel_exact {m : ℕ} {s : State m} (before : ExactBins s) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) : ExactBins (relabel s tags) := by
  intro b exactTag
  exact before b ((changes b).exact_source exactTag)

theorem swapped_exact {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b)
    (before : ExactBins s) : ExactBins (swapped data) := by
  intro i exactTag
  by_cases second : i = b
  · subst i; simp [swapped, Tag.exactContents] at exactTag
  by_cases first : i = a
  · subst i; simp [swapped, second, Tag.exactContents] at exactTag
  · simp only [swapped, Function.update_of_ne second, Function.update_of_ne first] at exactTag ⊢
    exact before i exactTag

theorem postprocess_exact {m : ℕ} {ε : ℝ} {s : State m} (before : ExactBins s) (choice : Choice m) :
    ExactBins (postprocess ε s choice) := by
  classical
  unfold postprocess
  split_ifs with existing
  · exact relabel_exact before _ (normalizeState_run s).relabels
  ·
    classical
    have admitted : ExactBins (admitQuarter s choice.bin) := by
      unfold admitQuarter
      split_ifs with guard
      · exact relabel_exact before _ (transfer_relabels s.tag choice.bin guard.1)
      · exact before
    have cleaned : ExactBins (normalizeState (admitQuarter s choice.bin)) :=
      relabel_exact admitted _ (normalizeState_run (admitQuarter s choice.bin)).relabels
    unfold postprocessNew
    split_ifs
    · unfold finishSwap
      dsimp only
      split_ifs
      · exact swapped_exact _ cleaned
      · exact cleaned
    · exact cleaned

theorem advance_exact {m : ℕ} {ε x : ℝ} {s t : State m} (before : ExactBins s)
    (step : advance ε s x = some t) : ExactBins t := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact postprocess_exact (dispatch_exact before choice found) choice

theorem run_exact {m : ℕ} {ε : ℝ} {s t : State m} (before : ExactBins s)
    (input : List ℝ) (success : run ε s input = some t) : ExactBins t := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at success; subst t; exact before
  | cons x rest ih =>
    simp only [run] at success
    cases step : advance ε s x with
    | none => simp [step] at success
    | some next =>
      simp only [step, Option.bind_some] at success
      exact ih (advance_exact before step) success


end BinStretching.Starting
