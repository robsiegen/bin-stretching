module

public import BinStretching.StartingExceptional

/-! # Big-item priority for existing two-quarter bins -/

@[expose] public section

namespace BinStretching.Starting

theorem runQueries_skip {m : ℕ} {ε x : ℝ} {s : State m} (head : Query m) (tail : List (Query m))
    (choice : Choice m) (found : runQueries ε s x (head :: tail) = some choice)
    (excluded : runQuery ε s x head ≠ some choice) :
    runQuery ε s x head = none ∧ runQueries ε s x tail = some choice := by
  simp only [runQueries] at found
  cases first : runQuery ε s x head with
  | none => exact ⟨rfl, by simpa only [first, Option.orElse_none] using found⟩
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    contradiction

theorem Ready.big_fits_pair {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (size : ItemKind.big.Range ε x) (b : Fin m) (pair : s.tag b = .quarterTwo) :
    s.assigned b + x ≤ 18 - 2 * ε := by
  have contents := ready.contents b
  rw [pair] at contents
  have level := contents.quarterTwo_level
  have upper := ready.upper b (by simp [pair])
  linarith [size.2, level.2]

theorem big_pair_rejected {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.big.Range ε x)
    (failed : runQuery ε s x ⟨.quarterTwoComplete, false,
      fun b => s.tag b = .quarterTwo ∧ canComplete ε s .big x b, fun _ => .quarterTwoFive⟩ = none) :
    tagCount s.tag .quarterTwo = 0 := by
  apply (count_zero s.tag (· == Tag.quarterTwo)).mpr
  intro b
  by_contra nonzero
  have tag : s.tag b = .quarterTwo := by simpa using nonzero
  have fits := ready.big_fits_pair size b tag
  have complete := dominant_complete hε size.1 (s.virtual b)
  exact (runQuery_none ε s x _).mp failed b
    (by simp [accepted, canComplete, tag, fits, niceAllowed, Tag.completeBin, complete])

theorem completionTarget_big {kind : ItemKind} {tag : Tag} (big : completionTarget kind tag = .quarterBig) :
    kind = .big ∧ tag = .quarterOne := by
  cases kind <;> cases tag <;> simp_all [completionTarget]

theorem stepOne_big_kind {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (choice : Choice m) (found : runQueries ε s x (stepOneQueries ε s kind x) = some choice)
    (target : choice.target = .quarterBig) : kind = .big := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  have spec := runQuery_spec ε s x query choice selected
  have out := spec.2.2.1.symm.trans target
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · contradiction
  · have active := spec.2.1
    dsimp only at out active
    rw [out] at active
    contradiction
  · contradiction
  · exact (completionTarget_big out).1
  · contradiction
  · exact (completionTarget_big out).1

theorem stepOne_newBig_noPair {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (choice : Choice m)
    (found : runQueries ε s x (stepOneQueries ε s .big x) = some choice)
    (target : choice.target = .quarterBig) (size : ItemKind.big.Range ε x) : tagCount s.tag .quarterTwo = 0 := by
  unfold stepOneQueries at found
  have skipped1 := runQueries_skip _ _ choice found (by
    intro selected
    have spec := runQuery_spec ε s x _ choice selected
    have out := spec.2.2.1.symm.trans target
    contradiction)
  have skipped2 := runQueries_skip _ _ choice skipped1.2 (by
    intro selected
    have spec := runQuery_spec ε s x _ choice selected
    have out := spec.2.2.1.symm.trans target
    have active := spec.2.1
    dsimp only at out active
    rw [out] at active
    contradiction)
  have skipped3 := runQueries_skip _ _ choice skipped2.2 (by
    intro selected
    have spec := runQuery_spec ε s x _ choice selected
    have out := spec.2.2.1.symm.trans target
    contradiction)
  exact big_pair_rejected ready hε size skipped3.1

end BinStretching.Starting
