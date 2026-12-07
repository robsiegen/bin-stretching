module

public import BinStretching.StartingBlockingLoads

/-! # The only complete bins below four top-weight units are swap sources -/

@[expose] public section

namespace BinStretching.Starting

theorem bigWeight_le_topWeight_below_dominant {ε x : ℝ} (hε : Admissible ε) (below : x ≤ 9 - ε) :
    bigWeight ε x ≤ topWeight ε x := by
  unfold bigWeight bigHalfWeight topWeight
  split_ifs <;> norm_num; linarith [hε.1]

theorem LargeComplete.top_weight_or_source {ε : ℝ} {xs : List ℝ}
    (hε : Admissible ε) (complete : LargeComplete ε xs) :
    4 ≤ (xs.map (topWeight ε)).sum ∨ ∃ big smalls, ItemKind.big.Range ε big ∧
      xs.Perm (big :: smalls) ∧ ∀ x ∈ smalls, topWeight ε x = 0 := by
  by_cases enough : 4 ≤ (xs.map (topWeight ε)).sum
  · exact Or.inl enough
  right
  have dominant : ∃ x ∈ xs, 9 - ε < x := by
    by_contra absent
    have below : ∀ x ∈ xs, x ≤ 9 - ε := by
      intro x member
      exact le_of_not_gt (fun larger => absent ⟨x, member, larger⟩)
    have compare (ys : List ℝ) (bounded : ∀ x ∈ ys, x ≤ 9 - ε) :
        (ys.map (bigWeight ε)).sum ≤ (ys.map (topWeight ε)).sum := by
      induction ys with
      | nil => simp
      | cons x rest ih =>
        have head := bigWeight_le_topWeight_below_dominant hε (bounded x (by simp))
        have tail := ih (fun y member => bounded y (List.mem_cons_of_mem _ member))
        simp only [List.map_cons, List.sum_cons]
        omega
    have bound := compare xs below
    have four := complete.1
    omega
  obtain ⟨big, member, above⟩ := dominant
  obtain ⟨front, rest, eq⟩ := List.mem_iff_append.mp member
  have perm : xs.Perm (big :: (front ++ rest)) := by rw [eq]; exact List.perm_middle
  have weight := (perm.map (topWeight ε)).sum_eq
  simp only [List.map_cons, List.sum_cons] at weight
  have three := topWeight_dominant hε above
  have zero : ((front ++ rest).map (topWeight ε)).sum = 0 := by omega
  have notTop : big ≤ 10 + 6 * ε := by
    by_contra bigger
    have four := topWeight_top hε (lt_of_not_ge bigger)
    omega
  refine ⟨big, front ++ rest, ⟨above, notTop⟩, perm, ?_⟩
  intro x member
  have bound := weight_sum_member (topWeight ε) member
  rw [zero] at bound
  omega

theorem Contents.complete_top_weight_or_swappable {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (b : Fin m) (tag : s.tag b = .complete) :
    4 ≤ ((s.virtual b).map (topWeight ε)).sum ∨ Swappable ε s b := by
  have complete := contents b
  rw [tag] at complete
  rcases complete.top_weight_or_source hε with enough | source
  · exact Or.inl enough
  · exact Or.inr ⟨tag, source⟩

end BinStretching.Starting
