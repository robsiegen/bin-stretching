module

public import BinStretching.StartingContents

/-! # Weight certificates for quarter classes and completion -/

@[expose] public section

namespace BinStretching.Starting

theorem bigWeight_dominant {ε x : ℝ} (hε : Admissible ε) (size : 9 - ε < x) : bigWeight ε x = 4 := by
  have large : ¬x ≤ 5 + ε := by linarith [hε.2]
  simp [bigWeight, bigHalfWeight, large, not_le.mpr size]

theorem bigWeight_middle {ε x : ℝ} (hε : Admissible ε) (size : 6 - 2 * ε < x) : 2 ≤ bigWeight ε x := by
  have above : ¬x ≤ 5 + ε := by linarith [hε.2]
  simp only [bigWeight, bigHalfWeight, above, ite_false]
  split_ifs <;> norm_num

theorem topWeight_positive {ε x : ℝ} (size : 3 - 3 * ε < x) : 1 ≤ topWeight ε x := by
  unfold topWeight
  rw [ite_eq_right_iff.mpr (fun h => False.elim (not_le.mpr size h))]
  split_ifs <;> omega

theorem topWeight_middle {ε x : ℝ} (hε : Admissible ε) (size : 6 - 2 * ε < x) : 2 ≤ topWeight ε x := by
  have low : ¬x ≤ 3 - 3 * ε := by linarith [hε.1]
  have middle : ¬x ≤ 5 + ε := by linarith [hε.2]
  simp only [topWeight, low, middle, ite_false]
  split_ifs <;> omega

theorem topWeight_dominant {ε x : ℝ} (hε : Admissible ε) (size : 9 - ε < x) : 3 ≤ topWeight ε x := by
  have low : ¬x ≤ 3 - 3 * ε := by linarith [hε.1]
  have middle : ¬x ≤ 5 + ε := by linarith [hε.2]
  simp only [topWeight, low, middle, not_le.mpr size, ite_false]
  split_ifs <;> omega

theorem topWeight_top {ε x : ℝ} (hε : Admissible ε) (size : 10 + 6 * ε < x) : topWeight ε x = 4 := by
  have low : ¬x ≤ 3 - 3 * ε := by linarith [hε.1]
  have middle : ¬x ≤ 5 + ε := by linarith [hε.1]
  have big : ¬x ≤ 9 - ε := by linarith [hε.1]
  simp [topWeight, low, middle, big, not_le.mpr size]

theorem LargeComplete.more {ε x : ℝ} {xs : List ℝ} (before : LargeComplete ε xs) :
    LargeComplete ε (x :: xs) := by
  constructor
  · have weight := before.1
    simp only [List.map_cons, List.sum_cons]
    omega
  · rcases before.2 with ⟨y, member, size⟩ | two
    · exact Or.inl ⟨y, List.mem_cons_of_mem _ member, size⟩
    · right
      simp only [List.filter_cons]
      split <;> simp_all; omega

theorem dominant_complete {ε x : ℝ} (hε : Admissible ε) (size : 9 - ε < x) (xs : List ℝ) :
    LargeComplete ε (x :: xs) := by
  constructor
  · simp only [List.map_cons, List.sum_cons, bigWeight_dominant hε size]
    omega
  · exact Or.inl ⟨x, by simp, by linarith [hε.2]⟩

theorem two_middle_complete {ε x y : ℝ} (hε : Admissible ε)
    (first : 6 - 2 * ε < x) (second : 6 - 2 * ε < y) (xs : List ℝ) :
    LargeComplete ε (x :: y :: xs) := by
  constructor
  · simp only [List.map_cons, List.sum_cons]
    have := bigWeight_middle hε first
    have := bigWeight_middle hε second
    omega
  · right
    simp [first, second]

theorem LargeComplete.perm {ε : ℝ} {xs ys : List ℝ} (h : LargeComplete ε xs) (perm : xs.Perm ys) :
    LargeComplete ε ys := by
  refine ⟨?_, ?_⟩
  · rw [← (perm.map (bigWeight ε)).sum_eq]; exact h.1
  · rcases h.2 with ⟨x, member, large⟩ | two
    · exact Or.inl ⟨x, perm.mem_iff.mp member, large⟩
    · right
      rw [← (perm.filter _).length_eq]
      exact two

theorem SingleFive.complete {ε q : ℝ} {xs : List ℝ} (h : SingleFive ε q xs) (hε : Admissible ε) :
    LargeComplete ε xs := by
  induction h with
  | top x size => exact dominant_complete hε (by linarith [hε.1]) [q]
  | bigExtra b x big weighted => exact (dominant_complete hε big.1 [q]).more
  | halves h x half above => exact two_middle_complete hε above half.1 [q]
  | halfFirst h x half above =>
    apply (two_middle_complete hε above half.1 [q]).perm
    exact List.Perm.cons x (.swap _ _ [])
  | more previous x nonneg ih => exact ih.more

theorem PairFive.complete {ε q r : ℝ} {xs : List ℝ} (h : PairFive ε q r xs) (hε : Admissible ε) :
    LargeComplete ε xs := by
  induction h with
  | dominant x size => exact dominant_complete hε size [r, q]
  | more previous x nonneg ih => exact ih.more

theorem SingleFive.top_weight {ε q : ℝ} {xs : List ℝ} (h : SingleFive ε q xs)
    (hε : Admissible ε) (quarter : ItemKind.quarter.Range ε q) : 5 ≤ (xs.map (topWeight ε)).sum := by
  have qw := topWeight_positive quarter.1
  induction h with
  | top x size => simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, topWeight_top hε size]; omega
  | bigExtra b x big weighted =>
    have := topWeight_dominant hε big.1
    have := topWeight_positive weighted
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | halves h x half above | halfFirst h x half above =>
    have := topWeight_middle hε half.1
    have := topWeight_middle hε above
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | more previous x nonneg ih => simp only [List.map_cons, List.sum_cons]; omega

theorem PairFive.top_weight {ε q r : ℝ} {xs : List ℝ} (h : PairFive ε q r xs)
    (hε : Admissible ε) (quarter : ItemKind.quarter.Range ε q) (other : ItemKind.quarter.Range ε r) :
    5 ≤ (xs.map (topWeight ε)).sum := by
  have qw := topWeight_positive quarter.1
  have rw := topWeight_positive other.1
  induction h with
  | dominant x size =>
    have := topWeight_dominant hε size
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | more previous x nonneg ih => simp only [List.map_cons, List.sum_cons]; omega

theorem Contents.quarterBig_complete {ε : ℝ} {xs : List ℝ} (h : Contents ε .quarterBig xs) (hε : Admissible ε) :
    LargeComplete ε xs := by
  obtain ⟨q, b, _, big, rfl⟩ := h
  exact dominant_complete hε big.1 [q]

end BinStretching.Starting
