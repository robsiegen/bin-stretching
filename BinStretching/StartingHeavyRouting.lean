module

public import BinStretching.StartingHeavyPostprocess

/-! # The routing cases that reset or preserve the heavy-volume potential -/

@[expose] public section

namespace BinStretching.Starting

def Rule.resetsVolume : Rule → Bool
  | .smallExisting | .smallBare | .smallEmpty | .quarterPair | .quarterBare | .quarterEmpty => true
  | _ => false

theorem dispatch_heavy_routing {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    (s.tag choice.bin = .complete → choice.target = .complete) ∧
    (choice.rule.resetsVolume = true → (classify ε x = .small ∨ classify ε x = .quarter) ∧
      choice.target.heavyComplete = false) ∧
    (choice.rule.resetsVolume = false → choice.target.lowStart = false ∧
      (choice.target.smallBin = true → (s.tag choice.bin).smallBin = true)) := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  obtain ⟨_, eligible, target, rule⟩ := runQuery_spec ε s x query choice selected
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals rw [target, rule]
    all_goals cases tag : s.tag choice.bin <;>
      simp_all [Rule.resetsVolume, Tag.heavyComplete, Tag.lowStart, Tag.smallBin,
        Tag.availableComplete, canComplete, Tag.completeBin, completionTarget]
    all_goals split_ifs <;> simp_all
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals rw [target, rule]
    all_goals try (split_ifs)
    all_goals cases tag : s.tag choice.bin <;>
      simp_all [Rule.resetsVolume, Tag.heavyComplete, Tag.lowStart, Tag.smallBin]

theorem dispatch_reset_heavy {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (frozen : FrozenInvariant ε s) (choice : Choice m)
    (found : dispatch ε s x = some choice) (reset : choice.rule.resetsVolume = true)
    (b : Fin m) (complete : (s.tag b).heavyComplete = true) : 12 + 4 * ε ≤ s.assigned b := by
  have routing := (dispatch_heavy_routing choice found).2.1 reset
  have small : x ≤ 5 + ε := by
    have size := classify_range ε x
    rcases routing.1 with kind | kind <;> rw [kind] at size
    · exact size.small_upper hε
    · linarith [size.2, hε.1]
  have member : choice.rule ∈ [Rule.smallExisting, .smallBare, .smallEmpty, .quarterPair, .quarterBare, .quarterEmpty] := by
    cases rule : choice.rule <;> simp_all [Rule.resetsVolume]
  have bound := stepOne_complete_heavy hε frozen small (dispatch_stepTwo_rejections choice found member) b (by
    cases tag : s.tag b <;> simp_all [Tag.heavyComplete, Tag.completeBin])
  linarith [hε.2]

theorem smallPart_sum_insert_mono {ε x : ℝ} (nonneg : 0 ≤ x) (xs : List ℝ) :
    (smallPart ε xs).sum ≤ (smallPart ε (x :: xs)).sum := by
  classical
  by_cases small : ItemKind.small.Range ε x
  · rw [smallPart_cons_small _ small, List.sum_cons]; linarith
  · rw [smallPart_cons_other _ small]

theorem dispatch_nonreset_lowSmall_origin {m : ℕ} {ε x : ℝ} {s : State m}
    (nonneg : 0 ≤ x) (choice : Choice m) (found : dispatch ε s x = some choice)
    (noReset : choice.rule.resetsVolume = false) (b : Fin m)
    (low : LowSmall ε (put s choice.bin x choice.target) b) : LowSmall ε s b := by
  by_cases same : b = choice.bin
  · subst b
    have old := ((dispatch_heavy_routing choice found).2.2 noReset).2
      (by simpa only [put, Function.update_self] using low.1)
    have bound := low.2
    simp only [put, Function.update_self] at bound
    exact ⟨old, lt_of_le_of_lt (smallPart_sum_insert_mono nonneg _) bound⟩
  · exact (put_lowSmall_other same).mp low

end BinStretching.Starting
