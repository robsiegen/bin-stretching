module

public import BinStretching.StartingBestFitTies

/-! # New complete bins use Best Fit while a low starting bin exists -/

@[expose] public section

namespace BinStretching.Starting

noncomputable def bestCompleteQuery {m : ℕ} (ε : ℝ) (s : State m) (kind : ItemKind) (x : ℝ) : Query m :=
  ⟨.bestComplete, true, fun b => canComplete ε s kind x b ∧ ¬(kind = .half ∧ s.tag b = .large),
    fun b => completionTarget kind (s.tag b)⟩

theorem stepOne_new_complete_query {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (choice : Choice m) (found : runQueries ε s x (stepOneQueries ε s kind x) = some choice)
    (target : choice.target = .complete) (old : s.tag choice.bin ≠ .complete) :
    runQuery ε s x (bestCompleteQuery ε s kind x) = some choice := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  have spec := runQuery_spec ε s x query choice selected
  have out := spec.2.2.1.symm.trans target
  have eligible := spec.2.1
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · contradiction
  · exact False.elim (old out)
  · contradiction
  · dsimp only at eligible out
    rw [eligible.1] at out
    cases kind <;> simp [completionTarget] at out
  · contradiction
  · exact selected

theorem stepTwo_complete_noLow {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} {kind : ItemKind}
    (ready : Ready ε xs s) (hε : Admissible ε) (size : kind.Range ε x)
    (choice : Choice m) (found : runQueries ε s x (stepTwoQueries ε s x kind) = some choice)
    (target : choice.target = .complete) : count s.tag Tag.lowStart = 0 := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  have spec := runQuery_spec ε s x query choice selected
  have out := spec.2.2.1.symm.trans target
  cases kind <;> simp only [stepTwoQueries] at member
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at out; split_ifs at out
    · contradiction
    · contradiction
  · split_ifs at member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst query; contradiction
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> contradiction
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> contradiction
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at out; split_ifs at out
    · have skipped := runQueries_skip_rule _ _ choice found (by
        have rule := spec.2.2.2
        simp only at rule
        simp [rule])
      exact halfExisting_none ready hε size skipped.1
    · contradiction
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst query; contradiction
  · simp at member
  · simp at member

theorem dispatch_new_complete_query {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (choice : Choice m)
    (found : dispatch ε s x = some choice) (target : choice.target = .complete)
    (old : s.tag choice.bin ≠ .complete) (low : 0 < count s.tag Tag.lowStart) :
    runQuery ε s x (bestCompleteQuery ε s (classify ε x) x) = some choice := by
  unfold dispatch at found
  rw [runQueries_append] at found
  cases first : runQueries ε s x (stepOneQueries ε s (classify ε x) x) with
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    exact stepOne_new_complete_query choice first target old
  | none =>
    simp only [first, Option.orElse_none] at found
    have zero := stepTwo_complete_noLow ready hε (classify_range ε x) choice found target
    omega

end BinStretching.Starting
