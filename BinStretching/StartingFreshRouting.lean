module

public import BinStretching.StartingCompleteHistory

/-! # Routing of bins opened after entry to a dense phase -/

@[expose] public section

namespace BinStretching.Starting

def Tag.fresh : Tag → Bool
  | .empty | .niceOne | .niceTwo | .large => true
  | tag => tag.completeBin

theorem dispatch_fresh_routing {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice)
    (noReset : choice.rule.resetsVolume = false) (notHalf : classify ε x ≠ .half)
    (old : (s.tag choice.bin).fresh = true) :
    choice.target.fresh = true ∧ (choice.target.completeBin = true →
      (s.tag choice.bin).completeBin = true ∨ choice.target = .complete ∨ choice.target = .niceThree) := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  obtain ⟨_, eligible, target, rule⟩ := runQuery_spec ε s x query choice selected
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals cases tag : s.tag choice.bin <;>
      simp_all [Tag.fresh, Tag.completeBin, canComplete, completionTarget, Tag.availableComplete]
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals cases tag : s.tag choice.bin <;> simp_all [Tag.fresh, Tag.completeBin, Rule.resetsVolume]

theorem dispatch_new_complete_origin {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice)
    (new : (s.tag choice.bin).completeBin = false) (targetComplete : choice.target = .complete) :
    canComplete ε s (classify ε x) x choice.bin ∨ classify ε x = .half := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  obtain ⟨_, eligible, target, _⟩ := runQuery_spec ε s x query choice selected
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at target eligible
    · simp_all
    · cases tag : s.tag choice.bin <;> simp_all [Tag.completeBin]
    · exact Or.inl eligible.2
    · exact Or.inl eligible.2
    · exact Or.inl eligible.2
    · exact Or.inl eligible.1
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at target eligible
    all_goals try exact Or.inr rfl
    all_goals cases tag : s.tag choice.bin <;> simp_all

theorem canComplete_fresh_large_weight {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s)
    (b : Fin m) (fresh : (s.tag b).fresh = true) (new : (s.tag b).completeBin = false)
    (notHalf : classify ε x ≠ .half) (notDominant : x ≤ 9 - ε)
    (can : canComplete ε s (classify ε x) x b) :
    8 ≤ ((x :: s.virtual b).map (largeWeight ε)).sum := by
  have content := contents b
  have weight := can.2.2.1.1
  have size := classify_range ε x
  cases tag : s.tag b <;> simp only [tag, Tag.fresh, Tag.completeBin] at fresh new
  all_goals try contradiction
  all_goals rw [tag] at content
  · change s.virtual b = [] at content
    simp only [content, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at weight
    have above := bigWeight_four_lower weight
    linarith
  · obtain ⟨y, large, eq⟩ := content
    have incoming : 6 + 2 * ε < x := by
      have allowed := can.1
      rw [tag] at allowed
      cases kind : classify ε x <;> simp only [kind, ItemKind.Range] at size
      · have zero := small_bigWeight hε size
        rw [eq] at weight
        have middle : bigWeight ε y = 2 := by
          have above : ¬y ≤ 5 + ε := by linarith [large.1, hε.1]
          simp [bigWeight, bigHalfWeight, above, large.2]
        simp [zero, middle] at weight
      · have zero := quarter_bigWeight hε size
        rw [eq] at weight
        have middle : bigWeight ε y = 2 := by
          have above : ¬y ≤ 5 + ε := by linarith [large.1, hε.1]
          simp [bigWeight, bigHalfWeight, above, large.2]
        simp [zero, middle] at weight
      · simp [kind, niceAllowed] at allowed
      · exact False.elim (notHalf kind)
      · exact size.1
      · linarith [size.1]
      · linarith [hε.1]
    simp [eq, largeWeight_large hε incoming, largeWeight_large hε large.1]
  · have dominant := canComplete_nice_dominant hε size contents b (Or.inl tag) can
    linarith
  · have dominant := canComplete_nice_dominant hε size contents b (Or.inr tag) can
    linarith

end BinStretching.Starting
