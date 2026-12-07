module

public import BinStretching.StartingItems

/-! # Selecting the small items used by a virtual swap

Zero-top-weight items have size at most 3-3ε. If their total exceeds
4-4ε, a portion has total between 4-4ε and the small-bin cap 6-6ε.
The rest stays with the frozen large-complete bin.
-/

@[expose] public section

namespace BinStretching.Starting

theorem prefix_cover (xs : List ℝ) (base target bound : ℝ)
    (boundNonneg : 0 ≤ bound) (before : base ≤ target)
    (sizes : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ bound) (enough : target ≤ base + xs.sum) :
    ∃ front rest, xs = front ++ rest ∧ target ≤ base + front.sum ∧ base + front.sum ≤ target + bound := by
  induction xs generalizing base with
  | nil =>
    refine ⟨[], [], rfl, ?_, ?_⟩ <;> simp only [List.sum_nil, add_zero] at * <;> linarith
  | cons x xs ih =>
    by_cases already : target ≤ base
    · refine ⟨[], x :: xs, rfl, ?_, ?_⟩ <;> simp only [List.sum_nil, add_zero] <;> linarith
    have size := sizes x (by simp)
    by_cases reaches : target ≤ base + x
    · exact ⟨[x], xs, rfl, by simpa using reaches, by simp only [List.sum_singleton]; linarith⟩
    · have nextEnough : target ≤ (base + x) + xs.sum := by simpa only [List.sum_cons, add_assoc] using enough
      obtain ⟨front, rest, eq, lower, upper⟩ := ih (base + x) (le_of_not_ge reaches)
        (fun y hy => sizes y (List.mem_cons_of_mem _ hy)) nextEnough
      exact ⟨x :: front, rest, by simp [eq], by simpa only [List.sum_cons, add_assoc] using lower,
        by simpa only [List.sum_cons, add_assoc] using upper⟩

theorem select_small_portion (xs : List ℝ) (t : ℝ) (positive : 0 < t)
    (sizes : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 3 * t) (enough : 4 * t ≤ xs.sum) :
    ∃ chosen rest, xs.Perm (chosen ++ rest) ∧ 4 * t ≤ chosen.sum ∧ chosen.sum ≤ 6 * t := by
  classical
  induction xs with
  | nil => simp only [List.sum_nil] at enough; linarith
  | cons x xs ih =>
    have head := sizes x (by simp)
    have tail : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 3 * t := fun y hy => sizes y (List.mem_cons_of_mem _ hy)
    by_cases tailEnough : 4 * t ≤ xs.sum
    · obtain ⟨chosen, rest, perm, lower, upper⟩ := ih tail tailEnough
      exact ⟨chosen, x :: rest, (perm.cons x).trans List.perm_middle.symm, lower, upper⟩
    · by_cases headSmall : x ≤ 2 * t
      · exact ⟨x :: xs, [], by simp, enough, by simp only [List.sum_cons]; linarith⟩
      · by_cases another : ∃ y ∈ xs, 2 * t < y
        · obtain ⟨y, member, large⟩ := another
          have upper := (tail y member).2
          obtain ⟨before, after, eq⟩ := List.mem_iff_append.mp member
          refine ⟨[x, y], before ++ after, ?_, ?_, ?_⟩
          · rw [eq]
            exact List.Perm.cons x List.perm_middle
          · simp only [List.sum_cons, List.sum_nil]; linarith
          · simp only [List.sum_cons, List.sum_nil]; linarith
        · have bounded : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 2 * t := by
            intro y member
            exact ⟨(tail y member).1, le_of_not_gt (fun larger => another ⟨y, member, larger⟩)⟩
          obtain ⟨front, rest, eq, lower, upper⟩ := prefix_cover xs x (4 * t) (2 * t)
            (by linarith) (by linarith) bounded (by simpa only [List.sum_cons] using enough)
          refine ⟨x :: front, rest, ?_, ?_, ?_⟩
          · rw [eq]; exact .refl _
          · simpa only [List.sum_cons] using lower
          · simp only [List.sum_cons]; linarith

theorem swap_portion {ε : ℝ} (hε : Admissible ε) (xs : List ℝ)
    (sizes : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 3 - 3 * ε) (enough : 4 - 4 * ε < xs.sum) :
    ∃ chosen rest, xs.Perm (chosen ++ rest) ∧ SmallContents ε chosen ∧ 4 - 4 * ε ≤ chosen.sum := by
  have positive : 0 < 1 - ε := by linarith [hε.2]
  obtain ⟨chosen, rest, perm, lower, upper⟩ := select_small_portion xs (1 - ε) positive
    (by intro x member; have h := sizes x member; constructor <;> linarith [h.1, h.2]) (by linarith)
  refine ⟨chosen, rest, perm, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro empty
    rw [empty, List.sum_nil] at lower
    linarith
  · intro x member
    exact Or.inl (sizes x (perm.mem_iff.mpr (List.mem_append_left _ member))).2
  · linarith
  · linarith

end BinStretching.Starting
