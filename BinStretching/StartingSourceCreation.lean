module

public import BinStretching.StartingSourcePriority

/-! # A newly created swap source excludes all unfinished quarter bins -/

@[expose] public section

namespace BinStretching.Starting

theorem Contents.light_noncomplete_below_dominant {ε : ℝ} {tag : Tag} {xs : List ℝ}
    (hε : Admissible ε) (contents : Contents ε tag xs) (incomplete : tag.completeBin = false)
    (light : (xs.map (topWeight ε)).sum ≤ 3) : ∀ x ∈ xs, x ≤ 9 - ε := by
  cases tag <;> simp only [Tag.completeBin] at incomplete
  all_goals try contradiction
  · change xs = [] at contents
    simp [contents]
  · intro x member
    have bound := (contents.2.1 x member).small_upper hε
    linarith [hε.2]
  · obtain ⟨q, quarter, rfl⟩ := contents
    intro x member
    simp only [List.mem_singleton] at member
    subst x; linarith [quarter.2, hε.1, hε.2]
  · obtain ⟨q, r, quarter, other, rfl⟩ := contents
    intro x member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> linarith [quarter.2, other.2, hε.1, hε.2]
  · have weight := contents.transferred_top_weight hε (Or.inl rfl)
    omega
  · obtain ⟨h, half, rfl⟩ := contents
    intro x member
    simp only [List.mem_singleton] at member
    subst x; linarith [half.2, hε.1, hε.2]
  · obtain ⟨h, smalls, half, small, perm⟩ := contents
    intro x member
    rcases List.mem_cons.mp (perm.mem_iff.mp member) with rfl | tail
    · linarith [half.2, hε.1, hε.2]
    · have bound := (small.2.1 x tail).small_upper hε
      linarith [hε.2]
  · obtain ⟨h, q, half, quarter, eq | eq⟩ := contents
    all_goals rw [eq]
    all_goals intro x member
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    all_goals rcases member with rfl | rfl <;> linarith [half.2, quarter.2, hε.1, hε.2]
  · obtain ⟨x, large, rfl⟩ := contents
    simpa using large.2
  · obtain ⟨x, nice, rfl⟩ := contents
    intro y member
    simp only [List.mem_singleton] at member
    subst y; linarith [nice.2, hε.1, hε.2]
  · obtain ⟨x, y, niceX, niceY, rfl⟩ := contents
    intro z member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> linarith [niceX.2, niceY.2, hε.1, hε.2]

theorem classify_of_big {ε x : ℝ} (hε : Admissible ε) (size : ItemKind.big.Range ε x) :
    classify ε x = .big := by
  have low : ¬x ≤ 3 - 3 * ε := by linarith [size.1, hε.1]
  have quarter : ¬x ≤ 4 - 4 * ε := by linarith [size.1, hε.1]
  have small : ¬x ≤ 5 + ε := by linarith [size.1, hε.1, hε.2]
  have nice : ¬x ≤ 6 - 2 * ε := by linarith [size.1, hε.1]
  have half : ¬x ≤ 6 + 2 * ε := by linarith [size.1, hε.1, hε.2]
  simp [classify, low, quarter, small, nice, half, not_le.mpr size.1, size.2]

theorem put_new_source_arrival_big {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (a : Fin m) (tag : Tag)
    (incomplete : (s.tag a).completeBin = false) (source : Swappable ε (put s a x tag) a) :
    ItemKind.big.Range ε x := by
  have weight := source.top_weight hε
  simp only [put, Function.update_self, List.map_cons, List.sum_cons] at weight
  have below := (contents a).light_noncomplete_below_dominant hε incomplete (by omega)
  obtain ⟨_, big, smalls, size, perm, _⟩ := source
  have member : big ∈ x :: s.virtual a := by
    simpa only [put, Function.update_self] using perm.mem_iff.mpr (List.mem_cons_self)
  rcases List.mem_cons.mp member with same | old
  · simpa only [same] using size
  · have bound := below big old
    linarith [size.1]

theorem dispatch_new_source_noQuarter {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (choice : Choice m)
    (found : dispatch ε s x = some choice) (incomplete : (s.tag choice.bin).completeBin = false)
    (source : Swappable ε (put s choice.bin x choice.target) choice.bin) :
    tagCount s.tag .quarterOne = 0 ∧ tagCount s.tag .quarterTwo = 0 := by
  have size := put_new_source_arrival_big hε ready.contents choice.bin choice.target incomplete source
  have target : choice.target = .complete := by simpa only [put, Function.update_self] using source.1
  exact dispatch_big_newComplete_noQuarter ready hε choice found (classify_of_big hε size) target incomplete

end BinStretching.Starting
