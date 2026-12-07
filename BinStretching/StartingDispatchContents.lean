module

public import BinStretching.StartingClassSteps

/-! # The dispatcher preserves the claimed bin contents -/

@[expose] public section

namespace BinStretching.Starting

def ContentsInvariant {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ b, Contents ε (s.tag b) (s.virtual b)

theorem small_singleton {ε x : ℝ} (hε : Admissible ε) (size : ItemKind.small.Range ε x) :
    SmallContents ε [x] := by
  refine ⟨by simp, by simpa, ?_⟩
  have upper := size.small_upper hε
  simp only [List.sum_singleton]
  linarith [hε.2]

theorem stepOne_contents {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (nonneg : 0 ≤ x) (size : kind.Range ε x) (contents : ContentsInvariant ε s)
    (query : Query m) (member : query ∈ stepOneQueries ε s kind x) (choice : Choice m)
    (found : runQuery ε s x query = some choice) : Contents ε choice.target (x :: s.virtual choice.bin) := by
  obtain ⟨_, eligible, target, _⟩ := runQuery_spec ε s x query choice found
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [target]; dsimp only at eligible ⊢
  · have old := contents choice.bin
    rw [eligible.2] at old
    obtain ⟨q, b, quarter, big, eq⟩ := old
    rw [eq]
    exact ⟨q, quarter, SingleFive.bigExtra b x big (nonSmall_lower hε size eligible.1)⟩
  · exact (contents choice.bin).complete_more eligible x nonneg
  · have next := completionTarget_contents hε size choice.bin (contents choice.bin) eligible.2
    simpa only [eligible.1, completionTarget] using next
  · exact completionTarget_contents hε size choice.bin (contents choice.bin) eligible.2
  · have next := completionTarget_contents hε size choice.bin (contents choice.bin) eligible.2
    simpa only [eligible.1, completionTarget] using next
  · exact completionTarget_contents hε size choice.bin (contents choice.bin) eligible.1

theorem stepTwo_contents {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (size : kind.Range ε x) (contents : ContentsInvariant ε s)
    (query : Query m) (member : query ∈ stepTwoQueries ε s x kind) (choice : Choice m)
    (found : runQuery ε s x query = some choice) : Contents ε choice.target (x :: s.virtual choice.bin) := by
  obtain ⟨_, eligible, target, _⟩ := runQuery_spec ε s x query choice found
  have old := contents choice.bin
  cases kind with
  | small =>
    simp only [stepTwoQueries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals rw [target]; dsimp only at eligible ⊢
    · have next := old.small_more hε eligible.1 size eligible.2
      rcases eligible.1 with tag | tag <;> simp [tag] at next ⊢ <;> exact next
    · rw [eligible] at old
      obtain ⟨h, half, eq⟩ := old
      rw [eq]
      exact ⟨h, [x], half, small_singleton hε size, .swap _ _ []⟩
    · rw [eligible] at old
      change s.virtual choice.bin = [] at old
      rw [old]
      exact small_singleton hε size
  | quarter =>
    simp only [stepTwoQueries] at member
    split_ifs at member with threshold
    · simp only [List.mem_singleton] at member
      subst query
      rw [target]
      dsimp only at eligible ⊢
      rw [eligible] at old
      obtain ⟨q, quarter, eq⟩ := old
      rw [eq]
      exact ⟨q, x, quarter, size, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      all_goals rw [target]; dsimp only at eligible ⊢
      · rw [eligible] at old
        obtain ⟨h, half, eq⟩ := old
        rw [eq]
        exact ⟨h, x, half, size, Or.inr rfl⟩
      · rw [eligible] at old
        change s.virtual choice.bin = [] at old
        rw [old]
        exact ⟨x, size, rfl⟩
  | nice =>
    simp only [stepTwoQueries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals rw [target]; dsimp only at eligible ⊢
    · rw [eligible] at old
      obtain ⟨a, b, ha, hb, eq⟩ := old
      rw [eq]
      exact ⟨a, b, x, [], ha, hb, size, by simp, rfl⟩
    · rw [eligible.2] at old
      obtain ⟨a, ha, eq⟩ := old
      rw [eq]
      exact ⟨a, x, ha, size, rfl⟩
    · rw [eligible] at old
      change s.virtual choice.bin = [] at old
      rw [old]
      exact ⟨x, size, rfl⟩
  | half =>
    simp only [stepTwoQueries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals rw [target]; dsimp only at eligible ⊢
    · rcases eligible with tag | tag
      · rw [tag] at old
        simp only [tag]
        exact ⟨x, s.virtual choice.bin, size, old, .refl _⟩
      · rw [tag] at old
        simp only [tag, ite_true]
        obtain ⟨q, quarter, eq⟩ := old
        rw [eq]
        exact ⟨x, q, size, quarter, Or.inl rfl⟩
    · rw [eligible] at old
      obtain ⟨large, range, eq⟩ := old
      rw [eq]
      exact two_middle_complete hε size.1 (by linarith [range.1, hε.1]) []
    · rw [eligible] at old
      change s.virtual choice.bin = [] at old
      rw [old]
      exact ⟨x, size, rfl⟩
  | large =>
    simp only [stepTwoQueries, List.mem_singleton] at member
    subst query
    rw [target]
    dsimp only at eligible ⊢
    rw [eligible] at old
    change s.virtual choice.bin = [] at old
    rw [old]
    exact ⟨x, size, rfl⟩
  | big | top => simp [stepTwoQueries] at member

theorem dispatch_contents {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (nonneg : 0 ≤ x) (contents : ContentsInvariant ε s)
    (choice : Choice m) (selected : dispatch ε s x = some choice) :
    Contents ε choice.target (x :: s.virtual choice.bin) := by
  obtain ⟨before, query, after, eq, _, found⟩ := runQueries_prefix ε s x _ choice selected
  have member : query ∈ stepOneQueries ε s (classify ε x) x ++ stepTwoQueries ε s x (classify ε x) := by
    rw [eq]; simp
  rcases List.mem_append.mp member with first | second
  · exact stepOne_contents hε nonneg (classify_range ε x) contents query first choice found
  · exact stepTwo_contents hε (classify_range ε x) contents query second choice found

theorem put_contents {m : ℕ} {ε x : ℝ} {s : State m}
    (contents : ContentsInvariant ε s) (b : Fin m) (tag : Tag) (next : Contents ε tag (x :: s.virtual b)) :
    ContentsInvariant ε (put s b x tag) := by
  intro i
  change Contents ε (Function.update s.tag b tag i) (Function.update s.virtual b (x :: s.virtual b) i)
  by_cases same : i = b
  · subst i; simpa only [Function.update_self] using next
  · rw [Function.update_of_ne same, Function.update_of_ne same]; exact contents i

end BinStretching.Starting
