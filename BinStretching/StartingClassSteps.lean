module

public import BinStretching.StartingDispatch

/-! # Class certificates for individual prescribed insertions -/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

theorem nonSmall_lower {ε x : ℝ} {kind : ItemKind} (hε : Admissible ε)
    (size : kind.Range ε x) (notSmall : kind ≠ .small) : 3 - 3 * ε < x := by
  cases kind with
  | small => contradiction
  | quarter => exact size.1
  | nice => linarith [size.1, hε.1]
  | half => linarith [size.1, hε.1]
  | large => linarith [size.1, hε.1]
  | big => linarith [size.1, hε.1]
  | top => change 10 + 6 * ε < x at size; linarith [size, hε.1]

theorem quarter_bigWeight {ε q : ℝ} (hε : Admissible ε) (quarter : ItemKind.quarter.Range ε q) :
    bigWeight ε q = 0 := by
  have bound : q ≤ 5 + ε := by linarith [quarter.2, hε.1]
  simp [bigWeight, bigHalfWeight, bound]

theorem half_bigWeight {ε h : ℝ} (hε : Admissible ε) (half : ItemKind.half.Range ε h) :
    bigWeight ε h = 2 := by
  have low : ¬h ≤ 5 + ε := by linarith [half.1, hε.2]
  have high : h ≤ 9 - ε := by linarith [half.2, hε.2]
  simp [bigWeight, bigHalfWeight, low, high]

theorem bigWeight_four_lower {ε x : ℝ} (weight : 4 ≤ bigWeight ε x) : 9 - ε < x := by
  by_contra no
  have bound : x ≤ 9 - ε := le_of_not_gt no
  simp only [bigWeight, bigHalfWeight, bound, ite_true] at weight
  split_ifs at weight <;> omega

theorem bigWeight_two_lower {ε x : ℝ} (weight : 2 ≤ bigWeight ε x) : 5 + ε < x := by
  by_contra no
  have bound : x ≤ 5 + ε := le_of_not_gt no
  simp [bigWeight, bigHalfWeight, bound] at weight

theorem topWeight_positive_lower {ε x : ℝ} (weight : 0 < topWeight ε x) : 3 - 3 * ε < x := by
  by_contra no
  have bound : x ≤ 3 - 3 * ε := le_of_not_gt no
  simp [topWeight, bound] at weight

theorem dominant_not_big_top {ε x : ℝ} {kind : ItemKind} (hε : Admissible ε)
    (size : kind.Range ε x) (dominant : 9 - ε < x) (notBig : kind ≠ .big) : 10 + 6 * ε < x := by
  cases kind <;> simp only [ItemKind.Range] at size
  · rcases size with low | high <;> linarith [hε.1, hε.2]
  · linarith [size.2, hε.2]
  · linarith [size.2, hε.1]
  · linarith [size.2, hε.2]
  · exact False.elim (not_lt_of_ge size.2 dominant)
  · contradiction
  · exact size

theorem middle_from_nice_rule {ε x : ℝ} {kind : ItemKind} (hε : Admissible ε)
    (size : kind.Range ε x) (weight : 2 ≤ bigWeight ε x) (nice : niceAllowed .halfQuarter kind = true) :
    6 - 2 * ε < x := by
  have above := bigWeight_two_lower weight
  cases kind <;> simp only [ItemKind.Range] at size
  · rcases size with low | high <;> linarith [hε.1]
  · linarith [size.2, hε.1]
  · simp [niceAllowed] at nice
  · exact size.1
  · linarith [size.1, hε.1]
  · linarith [size.1, hε.1]
  · linarith [size, hε.1]

theorem Contents.complete_more {ε : ℝ} {xs : List ℝ} {tag : Tag}
    (contents : Contents ε tag xs) (complete : tag.availableComplete = true) (x : ℝ) (nonneg : 0 ≤ x) :
    Contents ε tag (x :: xs) := by
  cases tag <;> simp only [Tag.availableComplete, Bool.false_eq_true] at complete
  · obtain ⟨q, quarter, five⟩ := contents
    exact ⟨q, quarter, five.more x nonneg⟩
  · obtain ⟨q, r, quarter, other, five⟩ := contents
    exact ⟨q, r, quarter, other, five.more x nonneg⟩
  · obtain ⟨a, b, c, extra, ha, hb, hc, positive, rfl⟩ := contents
    refine ⟨a, b, c, x :: extra, ha, hb, hc, ?_, rfl⟩
    intro y member
    rcases List.mem_cons.mp member with rfl | old
    · exact nonneg
    · exact positive y old
  · exact LargeComplete.more contents

theorem completionTarget_contents {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (size : kind.Range ε x) (b : Fin m)
    (contents : Contents ε (s.tag b) (s.virtual b)) (can : canComplete ε s kind x b) :
    Contents ε (completionTarget kind (s.tag b)) (x :: s.virtual b) := by
  obtain ⟨nice, notComplete, complete, weighted⟩ := can
  cases tag : s.tag b
  all_goals simp only [tag] at contents nice notComplete weighted
  all_goals simp only [completionTarget, Tag.completeBin, Bool.true_eq_false] at notComplete ⊢
  all_goals try exact complete
  · obtain ⟨q, quarter, eq⟩ := contents
    rw [eq] at complete ⊢
    have weight : 4 ≤ bigWeight ε x := by
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, quarter_bigWeight hε quarter, add_zero] using complete.1
    have dominant := bigWeight_four_lower weight
    split_ifs with big
    · subst kind
      exact ⟨q, x, quarter, size, rfl⟩
    · exact ⟨q, quarter, SingleFive.top x (dominant_not_big_top hε size dominant big)⟩
  · obtain ⟨q, r, quarter, other, eq⟩ := contents
    rw [eq] at complete ⊢
    have weight : 4 ≤ bigWeight ε x := by
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, quarter_bigWeight hε quarter,
        quarter_bigWeight hε other, add_zero] using complete.1
    exact ⟨q, r, quarter, other, PairFive.dominant x (bigWeight_four_lower weight)⟩
  · obtain ⟨q, big, quarter, sizeBig, eq⟩ := contents
    rw [eq]
    exact ⟨q, quarter, SingleFive.bigExtra big x sizeBig (topWeight_positive_lower (weighted trivial))⟩
  · obtain ⟨h, q, half, quarter, eq | eq⟩ := contents
    · rw [eq] at complete ⊢
      have lower := complete.1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, quarter_bigWeight hε quarter,
        half_bigWeight hε half] at lower
      have weight : 2 ≤ bigWeight ε x := by omega
      exact ⟨q, quarter, SingleFive.halves h x half (middle_from_nice_rule hε size weight nice)⟩
    · rw [eq] at complete ⊢
      have lower := complete.1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, quarter_bigWeight hε quarter,
        half_bigWeight hε half] at lower
      have weight : 2 ≤ bigWeight ε x := by omega
      exact ⟨q, quarter, SingleFive.halfFirst h x half (middle_from_nice_rule hε size weight nice)⟩

theorem SmallContents.smallPart_eq {ε : ℝ} {xs : List ℝ} (h : SmallContents ε xs) : smallPart ε xs = xs := by
  unfold smallPart
  apply List.filter_eq_self.mpr
  intro x member
  simpa using h.2.1 x member

theorem SmallContents.insert {ε x : ℝ} {xs : List ℝ} (h : SmallContents ε xs)
    (size : ItemKind.small.Range ε x) (fits : xs.sum + x ≤ 6 - 6 * ε) : SmallContents ε (x :: xs) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro y member
    rcases List.mem_cons.mp member with rfl | old
    · exact size
    · exact h.2.1 y old
  · simp only [List.sum_cons]; linarith

theorem half_not_small {ε h : ℝ} (hε : Admissible ε) (half : ItemKind.half.Range ε h) :
    ¬ItemKind.small.Range ε h := by
  intro small
  rcases small with low | high <;> linarith [half.1, hε.1, hε.2]

theorem Contents.halfSmall_smallPart {ε : ℝ} {xs smalls : List ℝ} {h : ℝ} (hε : Admissible ε)
    (half : ItemKind.half.Range ε h) (small : SmallContents ε smalls) (perm : xs.Perm (h :: smalls)) :
    (smallPart ε xs).sum = smalls.sum := by
  have filtered := (perm.filter (fun x => decide (ItemKind.small.Range ε x))).sum_eq
  have eq := small.smallPart_eq
  dsimp only [smallPart] at eq
  simpa only [smallPart, List.filter_cons, half_not_small hε half, decide_false, Bool.false_eq_true, ite_false, eq] using filtered

theorem Contents.small_more {ε x : ℝ} {xs : List ℝ} {tag : Tag} (hε : Admissible ε)
    (contents : Contents ε tag xs) (kind : tag = .small ∨ tag = .halfSmall)
    (size : ItemKind.small.Range ε x) (fits : (smallPart ε xs).sum + x ≤ 6 - 6 * ε) :
    Contents ε tag (x :: xs) := by
  rcases kind with rfl | rfl
  · have old : SmallContents ε xs := contents
    rw [old.smallPart_eq] at fits
    exact old.insert size fits
  · obtain ⟨h, smalls, half, small, perm⟩ := contents
    rw [Contents.halfSmall_smallPart hε half small perm] at fits
    exact ⟨h, x :: smalls, half, small.insert size fits, (perm.cons x).trans (.swap _ _ _)⟩

end BinStretching.Starting
