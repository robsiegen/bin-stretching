module

public import BinStretching.StartingReady

/-! # Consequences of the prescribed query priority -/

@[expose] public section

namespace BinStretching.Starting

theorem runQueries_member {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (queries : List (Query m))
    (choice : Choice m) (found : runQueries ε s x queries = some choice) :
    ∃ query ∈ queries, runQuery ε s x query = some choice := by
  obtain ⟨before, query, after, rfl, _, selected⟩ := runQueries_prefix ε s x queries choice found
  exact ⟨query, by simp, selected⟩

theorem runQueries_none {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (queries : List (Query m)) :
    runQueries ε s x queries = none ↔ ∀ query ∈ queries, runQuery ε s x query = none := by
  induction queries with
  | nil => simp [runQueries]
  | cons query rest ih =>
    cases h : runQuery ε s x query <;> simp [runQueries, h, ih]

theorem runQueries_append {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (first second : List (Query m)) :
    runQueries ε s x (first ++ second) =
      (runQueries ε s x first).orElse (fun _ => runQueries ε s x second) := by
  induction first with
  | nil => rfl
  | cons query rest ih =>
    simp only [List.cons_append, runQueries, ih]
    cases runQuery ε s x query <;> rfl

theorem stepOne_not_quarterEmpty {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (kind : ItemKind)
    (query : Query m) (member : query ∈ stepOneQueries ε s kind x) : query.rule ≠ .quarterEmpty := by
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem dispatch_quarterEmpty {m : ℕ} {ε x : ℝ} {s : State m} (choice : Choice m)
    (found : dispatch ε s x = some choice) (rule : choice.rule = .quarterEmpty) :
    classify ε x = .quarter ∧ s.tag choice.bin = .empty ∧ choice.target = .quarterOne ∧
      runQueries ε s x (stepOneQueries ε s (classify ε x) x) = none := by
  unfold dispatch at found
  rw [runQueries_append] at found
  cases first : runQueries ε s x (stepOneQueries ε s (classify ε x) x) with
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice first
    have spec := runQuery_spec ε s x query choice selected
    exact False.elim (stepOne_not_quarterEmpty ε s x _ query member (spec.2.2.2.symm.trans rule))
  | none =>
    simp only [first, Option.orElse_none] at found
    obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
    have spec := runQuery_spec ε s x query choice selected
    have qr : query.rule = .quarterEmpty := spec.2.2.2.symm.trans rule
    cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at member
    all_goals try { simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                    rcases member with rfl | rfl | rfl <;> contradiction }
    · split_ifs at member with threshold
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        subst query; contradiction
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · contradiction
        · exact ⟨rfl, spec.2.1, spec.2.2.1, rfl⟩
    all_goals simp at member

theorem stepOne_rejects_complete {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (none : runQueries ε s x (stepOneQueries ε s kind x) = none)
    (b : Fin m) (complete : s.tag b = .complete) : 18 - 2 * ε < s.assigned b + x := by
  have failed := (runQueries_none ε s x _).mp none
  have query := failed ⟨.complete, false, fun i => (s.tag i).availableComplete, s.tag⟩ (by simp [stepOneQueries])
  have rejected := (runQuery_none ε s x _).mp query b
  simp only [accepted, complete, Tag.availableComplete, ne_eq, reduceCtorEq, not_false_eq_true,
    true_and, not_le] at rejected
  exact rejected

end BinStretching.Starting
