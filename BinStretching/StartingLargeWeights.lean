module

public import BinStretching.StartingRejectionBounds

/-! # Large-item weight supplied by the actual starting-phase classes -/

@[expose] public section

namespace BinStretching.Starting

theorem largeWeight_middle {ε x : ℝ} (above : 6 - 2 * ε < x) : 2 ≤ largeWeight ε x := by
  simp only [largeWeight, largeHalfWeight, not_le.mpr above, ite_false]
  split_ifs <;> norm_num

theorem largeWeight_large {ε x : ℝ} (hε : Admissible ε) (above : 6 + 2 * ε < x) : largeWeight ε x = 4 := by
  have low : ¬x ≤ 6 - 2 * ε := by linarith [hε.1]
  simp [largeWeight, largeHalfWeight, low, not_le.mpr above]

theorem largeWeight_dominant {ε x : ℝ} (hε : Admissible ε) (above : 9 - ε < x) : largeWeight ε x = 4 :=
  largeWeight_large hε (by linarith [hε.2])

theorem small_bigWeight {ε x : ℝ} (hε : Admissible ε) (size : ItemKind.small.Range ε x) : bigWeight ε x = 0 := by
  simp [bigWeight, bigHalfWeight, size.small_upper hε]

theorem smalls_bigWeight {ε : ℝ} (hε : Admissible ε) (xs : List ℝ)
    (sizes : ∀ x ∈ xs, ItemKind.small.Range ε x) : (xs.map (bigWeight ε)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, small_bigWeight hε (sizes x (by simp)),
      ih (fun y member => sizes y (List.mem_cons_of_mem _ member)), zero_add]

theorem weight_sum_insert {w : ℝ → ℕ} {xs : List ℝ} {k : ℕ} (before : k ≤ (xs.map w).sum) (x : ℝ) :
    k ≤ ((x :: xs).map w).sum := by simp only [List.map_cons, List.sum_cons]; omega

theorem weight_sum_member (w : ℝ → ℕ) {xs : List ℝ} {x : ℝ} (member : x ∈ xs) : w x ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp at member
  | cons y rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | later
    · omega
    · have bound := ih later; omega

theorem SingleFive.large_weight {ε q : ℝ} {xs : List ℝ} (five : SingleFive ε q xs) (hε : Admissible ε) :
    4 ≤ (xs.map (largeWeight ε)).sum := by
  induction five with
  | top x size =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      largeWeight_dominant hε (show 9 - ε < x by linarith [hε.1])]
    omega
  | bigExtra b x big weighted =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, largeWeight_dominant hε big.1]
    omega
  | halves h x half above | halfFirst h x half above =>
    have first := largeWeight_middle half.1
    have second := largeWeight_middle above
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | more previous x nonneg ih => exact weight_sum_insert ih x

theorem PairFive.large_weight {ε q r : ℝ} {xs : List ℝ} (five : PairFive ε q r xs) (hε : Admissible ε) :
    4 ≤ (xs.map (largeWeight ε)).sum := by
  induction five with
  | dominant x size =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, largeWeight_dominant hε size]
    omega
  | more previous x nonneg ih => exact weight_sum_insert ih x

theorem Contents.quarterBig_large_weight {ε : ℝ} {xs : List ℝ} (contents : Contents ε .quarterBig xs) (hε : Admissible ε) :
    4 ≤ (xs.map (largeWeight ε)).sum := by
  obtain ⟨q, b, _, big, rfl⟩ := contents
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, largeWeight_dominant hε big.1]
  omega

theorem LargeComplete.not_all_below_middle {ε : ℝ} {xs : List ℝ} (hε : Admissible ε)
    (complete : LargeComplete ε xs) (below : ∀ x ∈ xs, x ≤ 6 - 2 * ε) : False := by
  rcases complete.2 with ⟨x, member, above⟩ | two
  · have bound := below x member; linarith [hε.1]
  · have none : xs.filter (fun x => decide (6 - 2 * ε < x)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x member
      simpa using not_lt.mpr (below x member)
    rw [none, List.length_nil] at two
    omega

theorem nice_rule_arrival {ε x : ℝ} {kind : ItemKind} (hε : Admissible ε) (size : kind.Range ε x)
    (allowed : niceAllowed .niceOne kind = true) : x ≤ 6 - 2 * ε ∨ 9 - ε < x := by
  cases kind <;> simp only [ItemKind.Range] at size
  · left; rcases size with low | high <;> linarith [hε.1, hε.2]
  · left; linarith [size.2, hε.1]
  · exact Or.inl size.2
  · simp [niceAllowed] at allowed
  · simp [niceAllowed] at allowed
  · exact Or.inr size.1
  · right; linarith [hε.1]

end BinStretching.Starting
