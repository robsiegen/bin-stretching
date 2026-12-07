module

public import BinStretching.StartingLargeWeights

/-! # The nice rule gives large weight when creating a complete bin -/

@[expose] public section

namespace BinStretching.Starting

theorem canComplete_large_weight {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (size : kind.Range ε x) (b : Fin m)
    (contents : Contents ε (s.tag b) (s.virtual b)) (can : canComplete ε s kind x b) :
    4 ≤ ((x :: s.virtual b).map (largeWeight ε)).sum := by
  obtain ⟨allowed, notComplete, complete, _⟩ := can
  have weight := complete.1
  cases tag : s.tag b <;> simp only [tag, Tag.completeBin] at notComplete
  all_goals try contradiction
  all_goals simp only [tag] at contents allowed
  · change s.virtual b = [] at contents
    rw [contents] at weight ⊢
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at weight ⊢
    rw [largeWeight_dominant hε (bigWeight_four_lower weight)]
  · have zero := smalls_bigWeight hε _ contents.2.1
    simp only [List.map_cons, List.sum_cons, zero, add_zero] at weight
    simp only [List.map_cons, List.sum_cons, largeWeight_dominant hε (bigWeight_four_lower weight)]
    omega
  · obtain ⟨q, quarter, eq⟩ := contents
    rw [eq] at weight ⊢
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, quarter_bigWeight hε quarter, add_zero] at weight
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, largeWeight_dominant hε (bigWeight_four_lower weight)]
    omega
  · obtain ⟨q, r, quarter, other, eq⟩ := contents
    rw [eq] at weight ⊢
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, quarter_bigWeight hε quarter,
      quarter_bigWeight hε other, add_zero] at weight
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, largeWeight_dominant hε (bigWeight_four_lower weight)]
    omega
  · exact weight_sum_insert (contents.quarterBig_large_weight hε) x
  · obtain ⟨h, half, eq⟩ := contents
    rw [eq] at weight ⊢
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, half_bigWeight hε half] at weight
    have new := largeWeight_middle (middle_from_nice_rule hε size (by omega) (by cases kind <;> simp_all [niceAllowed]))
    have old := largeWeight_middle half.1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · obtain ⟨h, smalls, half, small, perm⟩ := contents
    rw [((perm.cons x).map (bigWeight ε)).sum_eq] at weight
    simp only [List.map_cons, List.sum_cons, half_bigWeight hε half, smalls_bigWeight hε smalls small.2.1] at weight
    have new := largeWeight_middle (middle_from_nice_rule hε size (by omega) (by cases kind <;> simp_all [niceAllowed]))
    have old := largeWeight_middle half.1
    rw [((perm.cons x).map (largeWeight ε)).sum_eq]
    simp only [List.map_cons, List.sum_cons]
    omega
  · obtain ⟨h, q, half, quarter, eq | eq⟩ := contents
    all_goals rw [eq] at weight ⊢
    all_goals simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      half_bigWeight hε half, quarter_bigWeight hε quarter] at weight
    all_goals have new := largeWeight_middle (middle_from_nice_rule hε size (by omega) allowed)
    all_goals have old := largeWeight_middle half.1
    all_goals simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    all_goals omega
  · obtain ⟨y, large, eq⟩ := contents
    rw [eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, largeWeight_large hε large.1]
    omega
  · obtain ⟨y, nice, eq⟩ := contents
    rcases nice_rule_arrival hε size allowed with below | dominant
    · apply False.elim (complete.not_all_below_middle hε ?_)
      rw [eq]
      intro z member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact below
      · exact nice.2
    · simp only [List.map_cons, List.sum_cons, largeWeight_dominant hε dominant]
      omega
  · obtain ⟨y, z, niceY, niceZ, eq⟩ := contents
    have rule : niceAllowed .niceOne kind = true := by cases kind <;> simp_all [niceAllowed]
    rcases nice_rule_arrival hε size rule with below | dominant
    · apply False.elim (complete.not_all_below_middle hε ?_)
      rw [eq]
      intro a member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact below
      · exact niceZ.2
      · exact niceY.2
    · simp only [List.map_cons, List.sum_cons, largeWeight_dominant hε dominant]
      omega

end BinStretching.Starting
