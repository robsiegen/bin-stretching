module

public import BinStretching.StartingNiceFacts

/-! # The prescribed routing preserves the nice-bin bounds -/

@[expose] public section

namespace BinStretching.Starting

theorem completionTarget_noNice (kind : ItemKind) (tag : Tag) :
    (completionTarget kind tag).pendingNice = false ∧ completionTarget kind tag ≠ .niceTwo := by
  cases tag <;> cases kind <;> simp [completionTarget, Tag.pendingNice]

theorem stepOne_nice {m : ℕ} {ε x : ℝ} {s : State m} (before : NiceInvariant s.tag)
    (kind : ItemKind) (query : Query m) (member : query ∈ stepOneQueries ε s kind x)
    (choice : Choice m) (found : runQuery ε s x query = some choice) :
    NiceInvariant (put s choice.bin x choice.target).tag := by
  have spec := runQuery_spec ε s x query choice found
  apply before.update_noNew choice.bin choice.target
  all_goals simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [spec.2.2.1]
  all_goals simp only [(completionTarget_noNice kind _).1, (completionTarget_noNice kind _).2]
  all_goals simp [Tag.pendingNice]

theorem stepTwo_other_nice {m : ℕ} {ε x : ℝ} {s : State m} (before : NiceInvariant s.tag)
    (kind : ItemKind) (other : kind ≠ .nice) (query : Query m) (member : query ∈ stepTwoQueries ε s x kind)
    (choice : Choice m) (found : runQuery ε s x query = some choice) :
    NiceInvariant (put s choice.bin x choice.target).tag := by
  have spec := runQuery_spec ε s x query choice found
  have target := spec.2.2.1
  have noNice : choice.target.pendingNice = false ∧ choice.target ≠ .niceTwo := by
    cases kind <;> simp only [stepTwoQueries] at member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · dsimp only at target; rw [target]; split_ifs <;> simp [Tag.pendingNice]
      · rw [target]; simp [Tag.pendingNice]
      · rw [target]; simp [Tag.pendingNice]
    · split_ifs at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      · subst query; rw [target]; simp [Tag.pendingNice]
      · rcases member with rfl | rfl <;> rw [target] <;> simp [Tag.pendingNice]
    · contradiction
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · dsimp only at target; rw [target]; split_ifs <;> simp [Tag.pendingNice]
      · rw [target]; simp [Tag.pendingNice]
      · rw [target]; simp [Tag.pendingNice]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst query; rw [target]; simp [Tag.pendingNice]
    · simp at member
    · simp at member
  exact before.update_noNew choice.bin choice.target (by simp [noNice.1]) (by simp [noNice.2])

theorem stepTwo_nice {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (before : NiceInvariant s.tag) (size : ItemKind.nice.Range ε x)
    (choice : Choice m) (found : runQueries ε s x (stepTwoQueries ε s x .nice) = some choice) :
    NiceInvariant (put s choice.bin x choice.target).tag := by
  simp only [stepTwoQueries, runQueries] at found
  cases first : runQuery ε s x ⟨.niceTriple, false, fun b => s.tag b = .niceTwo, fun _ => .niceThree⟩ with
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    have spec := runQuery_spec ε s x _ choice first
    change NiceInvariant (Function.update s.tag choice.bin choice.target)
    rw [spec.2.2.1]
    exact before.update_noNew _ _ (by simp [Tag.pendingNice]) (by simp)
  | none =>
    simp only [first, Option.orElse_none] at found
    cases second : runQuery ε s x ⟨.nicePair, false, fun b => tagCount s.tag .niceOne = 2 ∧ s.tag b = .niceOne, fun _ => .niceTwo⟩ with
    | some c =>
      simp only [second, Option.orElse_some, Option.some.injEq] at found
      subst c
      have spec := runQuery_spec ε s x _ choice second
      change NiceInvariant (Function.update s.tag choice.bin choice.target)
      rw [spec.2.2.1]
      exact before.pair _ spec.2.1.2 spec.2.1.1
    | none =>
      simp only [second, Option.orElse_none] at found
      cases third : runQuery ε s x ⟨.niceEmpty, false, fun b => s.tag b = .empty, fun _ => .niceOne⟩ with
      | none => simp [third] at found
      | some c =>
        simp only [third, Option.orElse_some, Option.some.injEq] at found
        subst c
        have spec := runQuery_spec ε s x _ choice third
        change NiceInvariant (Function.update s.tag choice.bin choice.target)
        rw [spec.2.2.1]
        exact before.empty _ spec.2.1 (niceTriple_none ready hε size first) (nicePair_none ready hε size second)

theorem dispatch_nice {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (before : NiceInvariant s.tag) (choice : Choice m)
    (found : dispatch ε s x = some choice) : NiceInvariant (put s choice.bin x choice.target).tag := by
  have size := classify_range ε x
  unfold dispatch at found
  rw [runQueries_append] at found
  cases first : runQueries ε s x (stepOneQueries ε s (classify ε x) x) with
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice first
    exact stepOne_nice before _ query member choice selected
  | none =>
    simp only [first, Option.orElse_none] at found
    by_cases nice : classify ε x = .nice
    · rw [nice] at size found
      exact stepTwo_nice ready hε before size choice found
    · obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
      exact stepTwo_other_nice before _ nice query member choice selected

end BinStretching.Starting
