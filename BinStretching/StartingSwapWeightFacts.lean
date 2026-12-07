module

public import BinStretching.StartingThreatInterface

/-! # Exact top-weight characterization and origins of swap sources -/

@[expose] public section

namespace BinStretching.Starting

theorem topWeight_big {ε x : ℝ} (hε : Admissible ε) (big : ItemKind.big.Range ε x) : topWeight ε x = 3 := by
  have low : ¬x ≤ 3 - 3 * ε := by linarith [big.1, hε.1]
  have middle : ¬x ≤ 5 + ε := by linarith [big.1, hε.2]
  simp [topWeight, low, middle, not_le.mpr big.1, big.2]

theorem Swappable.top_weight {m : ℕ} {ε : ℝ} {s : State m} {b : Fin m}
    (source : Swappable ε s b) (hε : Admissible ε) : ((s.virtual b).map (topWeight ε)).sum = 3 := by
  obtain ⟨_, big, smalls, size, perm, zero⟩ := source
  have emptyWeight : (smalls.map (topWeight ε)).sum = 0 := by
    apply List.sum_eq_zero
    intro n member
    obtain ⟨x, inList, value⟩ := List.mem_map.mp member
    rw [← value]; exact zero x inList
  rw [(perm.map (topWeight ε)).sum_eq]
  simp only [List.map_cons, List.sum_cons, topWeight_big hε size, emptyWeight, add_zero]


theorem Contents.transferred_top_weight {ε : ℝ} {xs : List ℝ} {tag : Tag}
    (contents : Contents ε tag xs) (hε : Admissible ε)
    (origin : tag = .quarterBig ∨ tag = .quarterOneFive ∨ tag = .quarterTwoFive) :
    4 ≤ (xs.map (topWeight ε)).sum := by
  rcases origin with rfl | rfl | rfl
  · obtain ⟨q, big, quarter, size, eq⟩ := contents
    have := topWeight_positive quarter.1
    have := topWeight_dominant hε size.1
    simp only [eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · obtain ⟨q, quarter, five⟩ := contents
    have := five.top_weight hε quarter
    omega
  · obtain ⟨q, r, quarter, other, five⟩ := contents
    have := five.top_weight hε quarter other
    omega

theorem relabel_swappable_origin {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) (b : Fin m)
    (source : Swappable ε (relabel s tags) b) : Swappable ε s b := by
  have tag : tags b = .complete := source.1
  rcases changes b with eq | ⟨_, origin⟩
  · exact ⟨eq.trans tag, source.2⟩
  · have weight := (contents b).transferred_top_weight hε origin
    have three := source.top_weight hε
    change ((s.virtual b).map (topWeight ε)).sum = 3 at three
    omega

theorem admitQuarter_swappable_origin {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (a b : Fin m)
    (source : Swappable ε (admitQuarter s a) b) : Swappable ε s b := by
  classical
  unfold admitQuarter at source
  split_ifs at source with transfer
  · exact relabel_swappable_origin hε contents _ (transfer_relabels s.tag a transfer.1) b source
  · exact source

theorem normalizeState_swappable_origin {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (b : Fin m)
    (source : Swappable ε (normalizeState s) b) : Swappable ε s b :=
  relabel_swappable_origin hε contents _ (normalizeState_run s).relabels b source

theorem swapped_swappable_origin {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (data : SwapData ε s a b) (i : Fin m) (source : Swappable ε (swapped data) i) : Swappable ε s i := by
  have tag := source.1
  have second : i ≠ b := by intro same; subst i; simp [swapped] at tag
  have first : i ≠ a := by intro same; subst i; simp [swapped, second] at tag
  simpa only [Swappable, swapped, Function.update_of_ne first, Function.update_of_ne second] using source

theorem finishSwap_swappable_origin {m : ℕ} {ε : ℝ} {s : State m} (a b : Fin m)
    (source : Swappable ε (finishSwap ε s a) b) : Swappable ε s b := by
  classical
  unfold finishSwap at source
  split_ifs at source
  · exact swapped_swappable_origin _ b source
  · exact source

theorem postprocess_swappable_origin {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (choice : Choice m) (b : Fin m)
    (source : Swappable ε (postprocess ε s choice) b) : Swappable ε s b := by
  classical
  unfold postprocess at source
  split_ifs at source
  · exact normalizeState_swappable_origin hε ready.contents b source
  · have after : Swappable ε (normalizeState (admitQuarter s choice.bin)) b := by
      unfold postprocessNew at source
      split_ifs at source
      · exact finishSwap_swappable_origin _ b source
      · exact source
    have admitted := normalizeState_swappable_origin hε (ready.admitQuarter hε choice.bin).contents b after
    exact admitQuarter_swappable_origin hε ready.contents choice.bin b admitted

theorem put_existing_complete_swappable_origin {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (a : Fin m) (tag : Tag) (b : Fin m)
    (old : s.tag b = .complete) (source : Swappable ε (put s a x tag) b) : Swappable ε s b := by
  have three := source.top_weight hε
  by_cases same : b = a
  · subst b
    simp only [put, Function.update_self, List.map_cons, List.sum_cons] at three
    rcases Contents.complete_top_weight_or_swappable hε contents a old with enough | source
    · omega
    · exact source
  · simpa only [Swappable, put, Function.update_of_ne same] using source

end BinStretching.Starting
