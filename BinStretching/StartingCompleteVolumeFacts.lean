module

public import BinStretching.StartingNewCompleteQuery

/-! # Volume supplied by an individual newly complete bin -/

@[expose] public section

namespace BinStretching.Starting

theorem ExactBins.assigned_eq_virtual {m : ℕ} {s : State m} (exactBins : ExactBins s)
    (b : Fin m) (exactTag : (s.tag b).exactContents = true) : s.assigned b = (s.virtual b).sum := by
  have data := exactBins b exactTag
  exact data.2.trans data.1.sum_eq

theorem canComplete_nice_dominant {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (size : kind.Range ε x) (contents : ContentsInvariant ε s) (b : Fin m)
    (nice : s.tag b = .niceOne ∨ s.tag b = .niceTwo) (can : canComplete ε s kind x b) : 9 - ε < x := by
  have allowed : niceAllowed .niceOne kind = true := by
    rcases nice with tag | tag <;> have rule := can.1 <;> rw [tag] at rule
    all_goals cases kind <;> simp_all [niceAllowed]
  rcases nice_rule_arrival hε size allowed with below | dominant
  · apply False.elim (can.2.2.1.not_all_below_middle hε ?_)
    intro y member
    rcases List.mem_cons.mp member with rfl | old
    · exact below
    · have content := contents b
      rcases nice with tag | tag <;> rw [tag] at content
      · obtain ⟨z, sizeZ, eq⟩ := content
        rw [eq, List.mem_singleton] at old
        subst y; exact sizeZ.2
      · obtain ⟨z, w, sizeZ, sizeW, eq⟩ := content
        rw [eq] at old
        simp only [List.mem_cons, List.not_mem_nil, or_false] at old
        rcases old with rfl | rfl
        · exact sizeW.2
        · exact sizeZ.2
  · exact dominant

theorem canComplete_used_volume {m : ℕ} {ε x : ℝ} {s : State m} {kind : ItemKind}
    (hε : Admissible ε) (size : kind.Range ε x) (contents : ContentsInvariant ε s)
    (exactBins : ExactBins s) (smallVolume : SmallVolumeInvariant ε s) (b : Fin m)
    (can : canComplete ε s kind x b) (target : completionTarget kind (s.tag b) = .complete)
    (notHalfLarge : ¬(kind = .half ∧ s.tag b = .large))
    (nonempty : s.tag b ≠ .empty) (noBare : s.tag b ≠ .halfBare) (notLow : ¬LowSmall ε s b) :
    12 + 4 * ε ≤ s.assigned b + x := by
  have content := contents b
  have weight := can.2.2.1.1
  have allowed := can.1
  have incomplete := can.2.1
  cases tag : s.tag b <;> simp only [tag, Tag.completeBin] at incomplete
  all_goals try contradiction
  all_goals simp only [tag] at content target allowed
  · have zero := smalls_bigWeight hε _ content.2.1
    simp only [List.map_cons, List.sum_cons, zero, add_zero] at weight
    have incoming := bigWeight_four_lower weight
    have old := smallVolume.small_lower contents b tag notLow
    linarith [hε.2]
  · cases kind <;> simp [completionTarget] at target
  · simp [completionTarget] at target
  · simp [completionTarget] at target
  · have old := smallVolume.halfSmall_lower contents hε b tag notLow
    obtain ⟨h, smalls, half, small, perm⟩ := content
    rw [((perm.cons x).map (bigWeight ε)).sum_eq] at weight
    simp only [List.map_cons, List.sum_cons, half_bigWeight hε half,
      smalls_bigWeight hε smalls small.2.1] at weight
    have incoming := bigWeight_two_lower (show 2 ≤ bigWeight ε x by omega)
    linarith [hε.2]
  · simp [completionTarget] at target
  · obtain ⟨y, large, eq⟩ := content
    have old := exactBins.assigned_eq_virtual b (by simp [tag, Tag.exactContents])
    rw [eq, List.sum_singleton] at old
    have weightY : bigWeight ε y = 2 := by
      have above : ¬y ≤ 5 + ε := by linarith [large.1, hε.1]
      simp [bigWeight, bigHalfWeight, above, large.2]
    rw [eq] at weight
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, weightY] at weight
    have incoming := bigWeight_two_lower (show 2 ≤ bigWeight ε x by omega)
    have above : 6 + 2 * ε < x := by
      cases kind <;> simp only [ItemKind.Range] at size
      · have bound := ItemKind.Range.small_upper hε size; linarith
      · linarith [size.2, hε.1]
      · simp [niceAllowed] at allowed
      · exact False.elim (notHalfLarge ⟨rfl, tag⟩)
      · exact size.1
      · linarith [size.1, hε.2]
      · linarith [hε.1]
    linarith [large.1]
  · have incoming := canComplete_nice_dominant hε size contents b (Or.inl tag) can
    obtain ⟨y, nice, eq⟩ := content
    have old := exactBins.assigned_eq_virtual b (by simp [tag, Tag.exactContents])
    rw [eq, List.sum_singleton] at old
    linarith [nice.1, hε.2]
  · have incoming := canComplete_nice_dominant hε size contents b (Or.inr tag) can
    obtain ⟨y, z, niceY, niceZ, eq⟩ := content
    have old := exactBins.assigned_eq_virtual b (by simp [tag, Tag.exactContents])
    rw [eq] at old
    simp only [List.sum_cons, List.sum_nil] at old
    linarith [niceY.1, niceZ.1, hε.1, hε.2]

end BinStretching.Starting
