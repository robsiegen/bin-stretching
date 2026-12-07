module

public import BinStretching.StartingFrozenHistory

/-! # Complete bins are heavy when small or quarter items reach Step 2

This is the local rejection estimate in lem:newsq. Turning it into the
historical heavy-bin bounds needed by the good situations is separate.
-/

@[expose] public section

namespace BinStretching.Starting

theorem dispatch_stepTwo_rejections {m : ℕ} {ε x : ℝ} {s : State m} (choice : Choice m)
    (found : dispatch ε s x = some choice)
    (second : choice.rule ∈ [Rule.smallExisting, .smallBare, .smallEmpty, .quarterPair, .quarterBare, .quarterEmpty]) :
    runQueries ε s x (stepOneQueries ε s (classify ε x) x) = none := by
  unfold dispatch at found
  rw [runQueries_append] at found
  cases first : runQueries ε s x (stepOneQueries ε s (classify ε x) x) with
  | none => rfl
  | some picked =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst picked
    obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice first
    have rule := (runQuery_spec ε s x query choice selected).2.2.2
    simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem stepOne_rejects_available {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (failed : runQueries ε s x (stepOneQueries ε s kind x) = none) (b : Fin m)
    (complete : (s.tag b).availableComplete = true) : 18 - 2 * ε < s.assigned b + x := by
  have none := (runQueries_none ε s x _).mp failed
    ⟨.complete, false, fun b => (s.tag b).availableComplete, s.tag⟩ (by simp [stepOneQueries])
  have rejected := (runQuery_none ε s x _).mp none b
  have active : s.tag b ≠ .frozen := by intro frozen; simp [frozen, Tag.availableComplete] at complete
  by_contra fits
  exact rejected ⟨complete, active, le_of_not_gt fits⟩

theorem stepOne_complete_heavy {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (frozen : FrozenInvariant ε s) (small : x ≤ 5 + ε)
    (failed : runQueries ε s x (stepOneQueries ε s kind x) = none) (b : Fin m)
    (complete : (s.tag b).completeBin = true) : 13 - 3 * ε < s.assigned b := by
  by_cases fixed : s.tag b = .frozen
  · have bound := frozen b fixed
    linarith [hε.1]
  · have available : (s.tag b).availableComplete = true := by
      cases tag : s.tag b <;> simp_all [Tag.completeBin, Tag.availableComplete]
    have bound := stepOne_rejects_available failed b available
    linarith

end BinStretching.Starting
