module

public import BinStretching.StartingBareFacts

/-! # Preservation of the bare-half exclusion by prescribed routing -/

@[expose] public section

namespace BinStretching.Starting

theorem runQueries_skip_rule {m : ℕ} {ε x : ℝ} {s : State m} (head : Query m) (tail : List (Query m))
    (choice : Choice m) (found : runQueries ε s x (head :: tail) = some choice) (other : choice.rule ≠ head.rule) :
    runQuery ε s x head = none ∧ runQueries ε s x tail = some choice :=
  runQueries_skip head tail choice found (fun selected => other (runQuery_spec ε s x head choice selected).2.2.2)

theorem smallEmpty_noBare {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.small.Range ε x) (choice : Choice m)
    (found : runQueries ε s x (stepTwoQueries ε s x .small) = some choice) (rule : choice.rule = .smallEmpty) :
    tagCount s.tag .halfBare = 0 := by
  unfold stepTwoQueries at found
  have first := runQueries_skip_rule _ _ choice found (by simp [rule])
  have second := runQueries_skip_rule _ _ choice first.2 (by simp [rule])
  exact bare_query_none _ _ (ready.bare_fits_small hε size) second.1

theorem quarterEmpty_noBare {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.quarter.Range ε x) (choice : Choice m)
    (found : runQueries ε s x (stepTwoQueries ε s x .quarter) = some choice) (rule : choice.rule = .quarterEmpty) :
    tagCount s.tag .halfBare = 0 := by
  unfold stepTwoQueries at found
  split_ifs at found
  · have skipped := runQueries_skip_rule _ _ choice found (by simp [rule])
    simp [runQueries] at skipped
  · have skipped := runQueries_skip_rule _ _ choice found (by simp [rule])
    exact bare_query_none _ _ (ready.bare_fits_quarter hε size) skipped.1

theorem halfEmpty_noLow {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.half.Range ε x) (choice : Choice m)
    (found : runQueries ε s x (stepTwoQueries ε s x .half) = some choice) (rule : choice.rule = .halfEmpty) :
    count s.tag Tag.lowStart = 0 := by
  unfold stepTwoQueries at found
  have skipped := runQueries_skip_rule _ _ choice found (by simp [rule])
  exact halfExisting_none ready hε size skipped.1

theorem completionTarget_noBareLow (kind : ItemKind) (tag : Tag) :
    completionTarget kind tag ≠ .halfBare ∧ (completionTarget kind tag).lowStart = false := by
  cases tag <;> cases kind <;> simp [completionTarget, Tag.lowStart]

theorem stepOne_bare {m : ℕ} {ε x : ℝ} {s : State m} (before : BareInvariant s.tag)
    (kind : ItemKind) (query : Query m) (member : query ∈ stepOneQueries ε s kind x)
    (choice : Choice m) (found : runQuery ε s x query = some choice) :
    BareInvariant (put s choice.bin x choice.target).tag := by
  have spec := runQuery_spec ε s x query choice found
  have active := spec.2.1
  have out := spec.2.2.1
  apply before.update choice.bin choice.target
  · intro bare
    have target := out.symm.trans bare
    simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · contradiction
    · dsimp only at target active; rw [target] at active; contradiction
    · contradiction
    · exact False.elim ((completionTarget_noBareLow kind _).1 target)
    · contradiction
    · exact False.elim ((completionTarget_noBareLow kind _).1 target)
  · intro low
    simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rw [out] at low
    · contradiction
    · exact Or.inl low
    · contradiction
    · rw [(completionTarget_noBareLow kind _).2] at low; contradiction
    · contradiction
    · rw [(completionTarget_noBareLow kind _).2] at low; contradiction

theorem stepTwo_bare {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (before : BareInvariant s.tag) (kind : ItemKind) (size : kind.Range ε x)
    (choice : Choice m) (found : runQueries ε s x (stepTwoQueries ε s x kind) = some choice) :
    BareInvariant (put s choice.bin x choice.target).tag := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  have spec := runQuery_spec ε s x query choice selected
  have old := spec.2.1
  have out := spec.2.2.1
  have rule := spec.2.2.2
  change BareInvariant (Function.update s.tag choice.bin choice.target)
  cases kind <;> simp only [stepTwoQueries] at member
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at old out
      rw [out]
      split_ifs with half
      · exact before.update _ _ (by simp) (by simp [Tag.lowStart])
      · rcases old.1 with tag | tag
        · exact before.update _ _ (by simp) (fun _ => Or.inl (by simp [tag, Tag.lowStart]))
        · contradiction
    · rw [out]; exact before.update _ _ (by simp) (by simp [Tag.lowStart])
    · rw [out]; exact before.update _ _ (by simp) (fun _ => Or.inr (smallEmpty_noBare ready hε size choice found rule))
  · split_ifs at member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst query; rw [out]; exact before.update _ _ (by simp) (by simp [Tag.lowStart])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [out]; exact before.update _ _ (by simp) (by simp [Tag.lowStart])
      · rw [out]; exact before.update _ _ (by simp) (fun _ => Or.inr (quarterEmpty_noBare ready hε size choice found rule))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rw [out] <;> exact before.update _ _ (by simp) (by simp [Tag.lowStart])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at out; rw [out]; split_ifs <;> exact before.update _ _ (by simp) (by simp [Tag.lowStart])
    · rw [out]; exact before.update _ _ (by simp) (by simp [Tag.lowStart])
    · rw [out]; exact before.update _ _ (fun _ => halfEmpty_noLow ready hε size choice found rule) (by simp [Tag.lowStart])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst query; rw [out]; exact before.update _ _ (by simp) (by simp [Tag.lowStart])
  · simp at member
  · simp at member

theorem dispatch_bare {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (before : BareInvariant s.tag) (choice : Choice m)
    (found : dispatch ε s x = some choice) : BareInvariant (put s choice.bin x choice.target).tag := by
  unfold dispatch at found
  rw [runQueries_append] at found
  cases first : runQueries ε s x (stepOneQueries ε s (classify ε x) x) with
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice first
    exact stepOne_bare before _ query member choice selected
  | none =>
    simp only [first, Option.orElse_none] at found
    exact stepTwo_bare ready hε before _ (classify_range ε x) choice found

end BinStretching.Starting
