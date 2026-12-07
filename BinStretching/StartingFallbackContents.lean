module

public import BinStretching.StartingFallbackAccounting

/-! # Local contents certificates for partially classified continuation states -/

@[expose] public section

namespace BinStretching.Starting

theorem stepOne_contents_at {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (nonneg : 0 ≤ x) (size : kind.Range ε x)
    (query : Query m) (member : query ∈ stepOneQueries ε s kind x) (choice : Choice m)
    (contents : Contents ε (s.tag choice.bin) (s.virtual choice.bin))
    (eligible : query.eligible choice.bin) (target : choice.target = query.target choice.bin) : Contents ε choice.target (x :: s.virtual choice.bin) := by
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [target]; dsimp only at eligible ⊢
  · have old := contents
    rw [eligible.2] at old
    obtain ⟨q, b, quarter, big, eq⟩ := old
    rw [eq]
    exact ⟨q, quarter, SingleFive.bigExtra b x big (nonSmall_lower hε size eligible.1)⟩
  · exact (contents).complete_more eligible x nonneg
  · have next := completionTarget_contents hε size choice.bin (contents) eligible.2
    simpa only [eligible.1, completionTarget] using next
  · exact completionTarget_contents hε size choice.bin (contents) eligible.2
  · have next := completionTarget_contents hε size choice.bin (contents) eligible.2
    simpa only [eligible.1, completionTarget] using next
  · exact completionTarget_contents hε size choice.bin (contents) eligible.1

theorem stepTwo_contents_at {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (size : kind.Range ε x)
    (query : Query m) (member : query ∈ stepTwoQueries ε s x kind) (choice : Choice m)
    (contents : Contents ε (s.tag choice.bin) (s.virtual choice.bin))
    (eligible : query.eligible choice.bin) (target : choice.target = query.target choice.bin) : Contents ε choice.target (x :: s.virtual choice.bin) := by
  have old := contents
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


end BinStretching.Starting
