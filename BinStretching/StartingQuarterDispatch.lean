module

public import BinStretching.StartingMiddleInvariant

/-! # The real dispatcher induces the proved quarter-count transitions -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem half_decomposition {m : ℕ} (s : Partition m) :
    count s Tag.half = tagCount s .halfBare + tagCount s .halfSmall + tagCount s .halfQuarter := by
  simp only [tagCount, count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _; cases s b <;> decide

theorem MiddleInvariant.oneHalfQuarter {m : ℕ} {s : Partition m} (before : MiddleInvariant s)
    (b : Fin m) (half : s b = .halfQuarter) : (quarterCounts s).halfQ = 1 := by
  have positive := count_positive s (· == Tag.halfQuarter) b (by simp [half])
  have decomposition := half_decomposition s
  change tagCount s .halfQuarter = 1
  have bound := before.1
  change 0 < tagCount s .halfQuarter at positive
  omega

theorem MiddleInvariant.bare_noHalfQuarter {m : ℕ} {s : Partition m} (before : MiddleInvariant s)
    (b : Fin m) (half : s b = .halfBare) : (quarterCounts s).halfQ = 0 := by
  have positive := count_positive s (· == Tag.halfBare) b (by simp [half])
  have decomposition := half_decomposition s
  change tagCount s .halfQuarter = 0
  have bound := before.1
  change 0 < tagCount s .halfBare at positive
  omega

theorem noHalf_noHalfQuarter {m : ℕ} {s : Partition m} (none : count s Tag.half = 0) :
    (quarterCounts s).halfQ = 0 := by
  have decomposition := half_decomposition s
  change tagCount s .halfQuarter = 0
  omega

theorem completion_quarterStep {m : ℕ} {s : Partition m} (middle : MiddleInvariant s)
    (kind : ItemKind) (b : Fin m) (allowed : (s b).completeBin = false) :
    QuarterStep s (Function.update s b (completionTarget kind (s b))) := by
  by_cases half : s b = .halfQuarter
  · simpa only [half, completionTarget] using QuarterStep.fromHalf s b half (middle.oneHalfQuarter b half)
  cases tag : s b <;> simp only [tag, Tag.completeBin] at allowed
  all_goals try contradiction
  all_goals exact .stable _ _ _ (by cases kind <;> simp [sameQuarterRole, tag, completionTarget, Tag.q1, Tag.q2])

theorem stepOne_quarterStep {m : ℕ} {ε x : ℝ} {s : State m} (middle : MiddleInvariant s.tag)
    (kind : ItemKind) (query : Query m) (member : query ∈ stepOneQueries ε s kind x)
    (choice : Choice m) (found : runQuery ε s x query = some choice) :
    QuarterStep s.tag (put s choice.bin x choice.target).tag := by
  have spec := runQuery_spec ε s x query choice found
  have old := spec.2.1
  have target := spec.2.2.1
  change QuarterStep s.tag (Function.update s.tag choice.bin choice.target)
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [target]; exact .stable _ _ _ (by simp [sameQuarterRole, old.2, Tag.q1, Tag.q2])
  · rw [target]; exact .stable _ _ _ ⟨rfl, rfl, rfl⟩
  · rw [target]; exact .stable _ _ _ (by simp [sameQuarterRole, old.1, Tag.q1, Tag.q2])
  · rw [target]; exact completion_quarterStep middle kind _ old.2.2.1
  · rw [target]; exact .fromHalf _ _ old.1 (middle.oneHalfQuarter _ old.1)
  · rw [target]; exact completion_quarterStep middle kind _ old.1.2.1

theorem stepTwo_quarterStep {m : ℕ} {ε x : ℝ} {s : State m} (middle : MiddleInvariant s.tag)
    (kind : ItemKind) (noHalf : kind = .half → count s.tag Tag.half = 0)
    (query : Query m) (member : query ∈ stepTwoQueries ε s x kind)
    (choice : Choice m) (found : runQuery ε s x query = some choice) :
    QuarterStep s.tag (put s choice.bin x choice.target).tag := by
  have spec := runQuery_spec ε s x query choice found
  have old := spec.2.1
  have target := spec.2.2.1
  change QuarterStep s.tag (Function.update s.tag choice.bin choice.target)
  cases kind <;> simp only [stepTwoQueries] at member
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · simp only at old target
      rw [target]
      rcases old.1 with tag | tag <;> exact .stable _ _ _ (by simp [sameQuarterRole, tag, Tag.q1, Tag.q2])
    · rw [target]; exact .stable _ _ _ (by dsimp only at old; simp [sameQuarterRole, old, Tag.q1, Tag.q2])
    · rw [target]; exact .stable _ _ _ (by dsimp only at old; simp [sameQuarterRole, old, Tag.q1, Tag.q2])
  · split_ifs at member with threshold
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      subst query; rw [target]; exact .pair _ _ old threshold
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rw [target]; exact .newHalfQuarter _ _ old (middle.bare_noHalfQuarter _ old) (Nat.lt_of_not_ge threshold)
      · rw [target]; exact .newSingle _ _ old (Nat.lt_of_not_ge threshold)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [target]; exact .stable _ _ _ (by dsimp only at old; simp [sameQuarterRole, old, Tag.q1, Tag.q2])
    · rw [target]; exact .stable _ _ _ (by simp [sameQuarterRole, old.2, Tag.q1, Tag.q2])
    · rw [target]; exact .stable _ _ _ (by dsimp only at old; simp [sameQuarterRole, old, Tag.q1, Tag.q2])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    have noHQ := noHalf_noHalfQuarter (noHalf rfl)
    rcases member with rfl | rfl | rfl
    · simp only at old target
      rcases old with tag | tag
      · rw [target]; exact .stable _ _ _ (by simp [sameQuarterRole, tag, Tag.q1, Tag.q2])
      · rw [target]
        simpa [tag] using QuarterStep.toHalf s.tag choice.bin tag noHQ
    · rw [target]; exact .stable _ _ _ (by dsimp only at old; simp [sameQuarterRole, old, Tag.q1, Tag.q2])
    · rw [target]; exact .stable _ _ _ (by dsimp only at old; simp [sameQuarterRole, old, Tag.q1, Tag.q2])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst query; rw [target]; exact .stable _ _ _ (by dsimp only at old; simp [sameQuarterRole, old, Tag.q1, Tag.q2])
  · simp at member
  · simp at member

theorem dispatch_quarterStep {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (middle : MiddleInvariant s.tag) (choice : Choice m)
    (found : dispatch ε s x = some choice) : QuarterStep s.tag (put s choice.bin x choice.target).tag := by
  have size := classify_range ε x
  unfold dispatch at found
  rw [runQueries_append] at found
  cases first : runQueries ε s x (stepOneQueries ε s (classify ε x) x) with
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice first
    exact stepOne_quarterStep middle _ query member choice selected
  | none =>
    simp only [first, Option.orElse_none] at found
    obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
    refine stepTwo_quarterStep middle _ ?_ query member choice selected
    intro kind; rw [kind] at size first; exact stepOne_no_half ready hε size first

end BinStretching.Starting
