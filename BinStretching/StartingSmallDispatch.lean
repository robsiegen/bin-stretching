module

public import BinStretching.StartingSmallInsert

/-! # The real First Fit choices supply the small-bin history -/

@[expose] public section

namespace BinStretching.Starting

theorem BareInvariant.noSmall {m : ℕ} {s : Partition m} (bare : BareInvariant s) (middle : MiddleInvariant s)
    (b : Fin m) (tag : s b = .halfBare) (i : Fin m) : (s i).smallBin = false := by
  by_contra nonzero
  have small : (s i).smallBin = true := by cases h : (s i).smallBin <;> simp_all
  have barePositive := count_positive s (· == Tag.halfBare) b (by simp [tag])
  rcases Tag.smallBin_cases small with small | half
  · have lowPositive := count_positive s Tag.lowStart i (by simp [small, Tag.lowStart])
    rcases bare with none | none
    · change count s (· == Tag.halfBare) = 0 at none; omega
    · omega
  · have halfPositive := count_positive s (· == Tag.halfSmall) i (by simp [half])
    have decomposition := half_decomposition s
    have bound := middle.1
    simp only [tagCount] at decomposition
    omega

theorem completionTarget_noSmall (kind : ItemKind) (tag : Tag) : (completionTarget kind tag).smallBin = false := by
  cases tag <;> cases kind <;> simp [completionTarget, Tag.smallBin]

theorem stepOne_noSmall {m : ℕ} {ε x : ℝ} {s : State m} (kind : ItemKind)
    (choice : Choice m) (found : runQueries ε s x (stepOneQueries ε s kind x) = some choice) : choice.target.smallBin = false := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  have spec := runQuery_spec ε s x query choice selected
  have old := spec.2.1
  have target := spec.2.2.1
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [target]
  · rfl
  · dsimp only at old
    cases tag : s.tag choice.bin <;> simp_all [Tag.availableComplete, Tag.smallBin]
  · rfl
  · exact completionTarget_noSmall _ _
  · rfl
  · exact completionTarget_noSmall _ _

theorem stepTwo_small_rejection {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (used : Used s) (bare : BareInvariant s.tag) (middle : MiddleInvariant s.tag)
    (before : SmallRejection ε s) (size : ItemKind.small.Range ε x) (nonneg : 0 ≤ x)
    (choice : Choice m) (found : runQueries ε s x (stepTwoQueries ε s x .small) = some choice) :
    SmallRejection ε (put s choice.bin x choice.target) := by
  simp only [stepTwoQueries, runQueries] at found
  cases first : runQuery ε s x ⟨.smallExisting, false,
      fun b => (s.tag b = .small ∨ s.tag b = .halfSmall) ∧ (smallPart ε (s.virtual b)).sum + x ≤ 6 - 6 * ε,
      fun b => if s.tag b = .halfSmall then .halfSmall else .small⟩ with
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    have spec := runQuery_spec ε s x _ choice first
    have old : (s.tag choice.bin).smallBin = true := by
      rcases spec.2.1.1 with tag | tag <;> simp [tag, Tag.smallBin]
    exact put_smallRejection_add used before _ _ old size nonneg
      (fun i low order => smallExisting_rejects_before ready used hε choice first i low.1 order)
  | none =>
    simp only [first, Option.orElse_none] at found
    cases second : runQuery ε s x ⟨.smallBare, false, fun b => s.tag b = .halfBare, fun _ => .halfSmall⟩ with
    | some c =>
      simp only [second, Option.orElse_some, Option.some.injEq] at found
      subst c
      have spec := runQuery_spec ε s x _ choice second
      have old : s.tag choice.bin = .halfBare := spec.2.1
      have contents := ready.contents choice.bin
      rw [old] at contents
      obtain ⟨h, half, eq⟩ := contents
      apply put_smallRejection_new used before choice.bin choice.target
      · rw [eq, smallPart_cons_small _ size]
        simp [smallPart, half_not_small hε half]
      · intro i low
        have none := bare.noSmall middle choice.bin old i
        have yes := low.1
        rw [none] at yes
        contradiction
      · intro i low
        have none := bare.noSmall middle choice.bin old i
        have yes := low.1
        rw [none] at yes
        contradiction
    | none =>
      simp only [second, Option.orElse_none] at found
      cases third : runQuery ε s x ⟨.smallEmpty, false, fun b => s.tag b = .empty, fun _ => .small⟩ with
      | none => simp [third] at found
      | some c =>
        simp only [third, Option.orElse_some, Option.some.injEq] at found
        subst c
        have spec := runQuery_spec ε s x _ choice third
        have old : s.tag choice.bin = .empty := spec.2.1
        have contents := ready.contents choice.bin
        rw [old] at contents
        have empty : s.virtual choice.bin = [] := contents
        apply put_smallRejection_new used before choice.bin choice.target
        · rw [empty, smallPart_cons_small _ size]; rfl
        · intro i low
          have absent : choice.bin ∉ s.order := by rw [used choice.bin]; simp [old]
          rw [recordFirstUse_new_idx _ _ absent, recordFirstUse_idx _ _ _ (used.small_member i low.1)]
          exact Nat.not_lt_of_ge (Nat.le_of_lt (List.idxOf_lt_length_of_mem (used.small_member i low.1)))
        · intro i low
          exact smallExisting_none_rejects ready hε first i low.1

theorem stepTwo_other_smallRejection {m : ℕ} {ε x : ℝ} {s : State m} (hε : Admissible ε)
    (used : Used s) (before : SmallRejection ε s) (kind : ItemKind) (other : kind ≠ .small)
    (size : kind.Range ε x) (choice : Choice m)
    (found : runQueries ε s x (stepTwoQueries ε s x kind) = some choice) :
    SmallRejection ε (put s choice.bin x choice.target) := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  have spec := runQuery_spec ε s x query choice selected
  have old := spec.2.1
  have target := spec.2.2.1
  cases kind <;> simp only [stepTwoQueries] at member
  · contradiction
  · split_ifs at member <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    · subst query; apply put_smallRejection_removed used before; rw [target]; rfl
    · rcases member with rfl | rfl <;> apply put_smallRejection_removed used before <;> rw [target] <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> apply put_smallRejection_removed used before <;> rw [target] <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · dsimp only at old target
      rcases old with tag | tag
      · exact put_smallRejection_same used before _ _ (by simp [tag, Tag.smallBin])
          (smallPart_cons_other _ (half_not_small hε size))
      · apply put_smallRejection_removed used before
        simp [target, tag, Tag.smallBin]
    · apply put_smallRejection_removed used before; rw [target]; rfl
    · apply put_smallRejection_removed used before; rw [target]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    subst query; apply put_smallRejection_removed used before; rw [target]; rfl
  · simp at member
  · simp at member

theorem dispatch_smallRejection {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (used : Used s) (bare : BareInvariant s.tag) (middle : MiddleInvariant s.tag)
    (before : SmallRejection ε s) (nonneg : 0 ≤ x) (choice : Choice m)
    (found : dispatch ε s x = some choice) : SmallRejection ε (put s choice.bin x choice.target) := by
  have size := classify_range ε x
  unfold dispatch at found
  rw [runQueries_append] at found
  cases first : runQueries ε s x (stepOneQueries ε s (classify ε x) x) with
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    exact put_smallRejection_removed used before _ _ (stepOne_noSmall _ choice first)
  | none =>
    simp only [first, Option.orElse_none] at found
    by_cases small : classify ε x = .small
    · rw [small] at size found
      exact stepTwo_small_rejection ready hε used bare middle before size nonneg choice found
    · exact stepTwo_other_smallRejection hε used before _ small size choice found

end BinStretching.Starting
