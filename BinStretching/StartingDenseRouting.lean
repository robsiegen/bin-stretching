module

public import BinStretching.StartingDenseEntry

/-! # Routing facts for preserving complete quarter bins in the dense phase -/

@[expose] public section

namespace BinStretching.Starting

theorem dispatch_dense_routing {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    ((s.tag choice.bin).completeBin = true → choice.rule = .complete) ∧
    ((s.tag choice.bin).q2 = true → choice.target.q2 = true) ∧
    (choice.target = .quarterBig → s.tag choice.bin = .quarterOne) ∧
    (choice.rule = .complete → choice.target = s.tag choice.bin) := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  obtain ⟨_, eligible, target, rule⟩ := runQuery_spec ε s x query choice selected
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals cases tag : s.tag choice.bin <;>
      simp_all [Tag.completeBin, Tag.q2, canComplete, completionTarget, Tag.availableComplete]
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals cases tag : s.tag choice.bin <;> simp_all [Tag.completeBin, Tag.q2]

theorem dispatch_q2_mono {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    (quarterCounts s.tag).q2 ≤ (quarterCounts (put s choice.bin x choice.target).tag).q2 := by
  apply count_mono
  intro b old
  by_cases same : b = choice.bin
  · subst b; simpa only [put, Function.update_self] using (dispatch_dense_routing choice found).2.1 old
  · simpa only [put, Function.update_of_ne same] using old

theorem dispatch_no_quarterBig {m : ℕ} {ε x : ℝ} {s : State m}
    (noBig : tagCount s.tag .quarterBig = 0) (noLow : count s.tag Tag.lowStart = 0)
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    tagCount (put s choice.bin x choice.target).tag .quarterBig = 0 := by
  apply (tagCount_zero_iff _ _).mpr
  intro b big
  by_cases same : b = choice.bin
  · subst b
    have target : choice.target = .quarterBig := by simpa only [put, Function.update_self] using big
    have origin := (dispatch_dense_routing choice found).2.2.1 target
    have low := (count_zero s.tag Tag.lowStart).mp noLow choice.bin
    simp [origin, Tag.lowStart] at low
  · have old : s.tag b = .quarterBig := by simpa only [put, Function.update_of_ne same] using big
    exact (tagCount_zero_iff _ _).mp noBig b old

end BinStretching.Starting
