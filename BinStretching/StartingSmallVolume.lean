module

public import BinStretching.StartingSmallVolumeInvariant

/-! # Lower bounds on the assigned volume outside the small exceptions -/

@[expose] public section

namespace BinStretching.Starting

theorem SmallVolumeInvariant.small_lower {m : ℕ} {ε : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) (contents : ContentsInvariant ε s)
    (b : Fin m) (tag : s.tag b = .small) (notLow : ¬LowSmall ε s b) :
    4 - 4 * ε ≤ s.assigned b := by
  have content := contents b
  rw [tag] at content
  have parts := (show SmallContents ε (s.virtual b) from content).smallPart_eq
  have bound := before b (by simp [tag, Tag.smallBin])
  have full : 4 - 4 * ε ≤ (smallPart ε (s.virtual b)).sum := by
    by_contra tooSmall
    exact notLow ⟨by simp [tag, Tag.smallBin], lt_of_not_ge tooSmall⟩
  rw [min_eq_left full, parts] at bound
  linarith

theorem SmallVolumeInvariant.halfSmall_lower {m : ℕ} {ε : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) (contents : ContentsInvariant ε s) (hε : Admissible ε)
    (b : Fin m) (tag : s.tag b = .halfSmall) (notLow : ¬LowSmall ε s b) :
    10 - 6 * ε < s.assigned b := by
  have content := contents b
  rw [tag] at content
  obtain ⟨h, smalls, half, small, perm⟩ := content
  have bound := before b (by simp [tag, Tag.smallBin])
  have full : 4 - 4 * ε ≤ (smallPart ε (s.virtual b)).sum := by
    by_contra tooSmall
    exact notLow ⟨by simp [tag, Tag.smallBin], lt_of_not_ge tooSmall⟩
  rw [min_eq_left full, Contents.halfSmall_smallPart hε half small perm,
    perm.sum_eq, List.sum_cons] at bound
  linarith [half.1]



end BinStretching.Starting
