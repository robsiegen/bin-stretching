module

public import BinStretching.StartingClassWeights

/-! # A departing singleton nice bin leaves a weight surplus -/

@[expose] public section

namespace BinStretching.Starting

theorem canComplete_nice_surplus {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (size : kind.Range ε x) (contents : ContentsInvariant ε s) (b : Fin m)
    (old : s.tag b = .niceOne) (can : canComplete ε s kind x b) :
    6 ≤ ((x :: s.virtual b).map (bigWeight ε)).sum := by
  obtain ⟨allowed, _, complete, _⟩ := can
  have content := contents b
  rw [old] at content allowed
  obtain ⟨y, nice, eq⟩ := content
  rcases nice_rule_arrival hε size allowed with below | dominant
  · apply False.elim (complete.not_all_below_middle hε ?_)
    rw [eq]
    intro z member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact below
    · exact nice.2
  · have weight := bigWeight_above_nice nice.1
    simp only [eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bigWeight_dominant hε dominant]
    omega

theorem stepOne_nice_departure {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (size : kind.Range ε x) (contents : ContentsInvariant ε s)
    (query : Query m) (member : query ∈ stepOneQueries ε s kind x)
    (choice : Choice m) (found : runQuery ε s x query = some choice) (old : s.tag choice.bin = .niceOne) :
    6 ≤ ((x :: s.virtual choice.bin).map (bigWeight ε)).sum := by
  obtain ⟨_, eligible, _, _⟩ := runQuery_spec ε s x query choice found
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only at eligible
  all_goals simp [old, Tag.availableComplete] at eligible
  exact canComplete_nice_surplus hε size contents choice.bin old eligible

theorem stepTwo_nice_departure {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (query : Query m) (member : query ∈ stepTwoQueries ε s x kind)
    (choice : Choice m) (found : runQuery ε s x query = some choice) (old : s.tag choice.bin = .niceOne) :
    tagCount s.tag .niceOne = 2 := by
  obtain ⟨_, eligible, target, _⟩ := runQuery_spec ε s x query choice found
  cases kind <;> simp only [stepTwoQueries] at member
  all_goals try (split_ifs at member)
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals rcases member with rfl | rfl | rfl
  all_goals simp_all

theorem dispatch_nice_departure {m : ℕ} {ε x : ℝ} {s : State m} (hε : Admissible ε)
    (contents : ContentsInvariant ε s) (choice : Choice m) (found : dispatch ε s x = some choice)
    (old : s.tag choice.bin = .niceOne) :
    tagCount s.tag .niceOne = 2 ∨ 6 ≤ ((x :: s.virtual choice.bin).map (bigWeight ε)).sum := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  rcases List.mem_append.mp member with first | second
  · exact Or.inr (stepOne_nice_departure hε (classify_range ε x) contents query first choice selected old)
  · exact Or.inl (stepTwo_nice_departure query second choice selected old)

theorem dispatch_creates_niceTwo {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice) (target : choice.target = .niceTwo) :
    tagCount s.tag .niceOne = 2 := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  obtain ⟨_, eligible, tag, _⟩ := runQuery_spec ε s x query choice selected
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at eligible tag
    · rw [tag] at target; contradiction
    · rw [← tag, target] at eligible; simp [Tag.availableComplete] at eligible
    · rw [tag] at target; contradiction
    · exact False.elim ((completionTarget_noNice (classify ε x) (s.tag choice.bin)).2 (tag.symm.trans target))
    · rw [tag] at target; contradiction
    · exact False.elim ((completionTarget_noNice (classify ε x) (s.tag choice.bin)).2 (tag.symm.trans target))
  · generalize classify ε x = kind at second
    cases kind <;> simp only [stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at tag eligible
    all_goals try (split_ifs at tag)
    all_goals simp_all

end BinStretching.Starting
