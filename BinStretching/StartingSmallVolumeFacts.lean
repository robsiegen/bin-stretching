module

public import BinStretching.StartingTopThreat

/-! # Assigned small volume retains its required lower bound after swaps

For small and half-small bins, the assigned volume available to the small
items is at least their virtual volume capped at `4 - 4 * ε`.
-/

@[expose] public section

namespace BinStretching.Starting

def SmallVolumeInvariant {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ b, (s.tag b).smallBin = true →
    (s.virtual b).sum + min (4 - 4 * ε) (smallPart ε (s.virtual b)).sum ≤
      s.assigned b + (smallPart ε (s.virtual b)).sum

theorem min_add_le_add_min (k a x : ℝ) (nonneg : 0 ≤ x) :
    min k (x + a) ≤ x + min k a := by
  by_cases low : a ≤ k
  · rw [min_eq_right low]
    exact min_le_right _ _
  · rw [min_eq_left (le_of_not_ge low)]
    exact (min_le_left _ _).trans (by linarith)

theorem initial_smallVolume (ε : ℝ) (m : ℕ) : SmallVolumeInvariant ε (initial m) := by
  intro b small
  simp [initial, Tag.smallBin] at small

theorem put_smallVolume {m : ℕ} {ε x : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) (b : Fin m) (tag : Tag)
    (atSelected : tag.smallBin = true →
      (x :: s.virtual b).sum + min (4 - 4 * ε) (smallPart ε (x :: s.virtual b)).sum ≤
        (s.assigned b + x) + (smallPart ε (x :: s.virtual b)).sum) :
    SmallVolumeInvariant ε (put s b x tag) := by
  intro i small
  by_cases same : i = b
  · subst i
    simp only [put, Function.update_self] at small ⊢
    exact atSelected small
  · simp only [put, Function.update_of_ne same] at small ⊢
    exact before i small

theorem put_smallVolume_removed {m : ℕ} {ε x : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) (b : Fin m) (tag : Tag)
    (removed : tag.smallBin = false) : SmallVolumeInvariant ε (put s b x tag) := by
  apply put_smallVolume before
  simp [removed]

theorem put_smallVolume_exact {m : ℕ} {ε x : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) (exactBins : ExactBins s) (b : Fin m) (tag : Tag)
    (old : (s.tag b).exactContents = true) : SmallVolumeInvariant ε (put s b x tag) := by
  apply put_smallVolume before
  intro _
  have exactBin := exactBins b old
  have exactVolume := exactBin.2.trans exactBin.1.sum_eq
  have bounded := min_le_right (4 - 4 * ε) (smallPart ε (x :: s.virtual b)).sum
  simp only [List.sum_cons]
  linarith

theorem put_smallVolume_small {m : ℕ} {ε x : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) (b : Fin m) (tag : Tag)
    (old : (s.tag b).smallBin = true) (small : ItemKind.small.Range ε x) (nonneg : 0 ≤ x) :
    SmallVolumeInvariant ε (put s b x tag) := by
  apply put_smallVolume before
  intro _
  have bound := before b old
  have growth := min_add_le_add_min (4 - 4 * ε) (smallPart ε (s.virtual b)).sum x nonneg
  simp only [smallPart_cons_small _ small, List.sum_cons]
  linarith

theorem put_smallVolume_other {m : ℕ} {ε x : ℝ} {s : State m}
    (before : SmallVolumeInvariant ε s) (b : Fin m) (tag : Tag)
    (old : (s.tag b).smallBin = true) (other : ¬ItemKind.small.Range ε x) :
    SmallVolumeInvariant ε (put s b x tag) := by
  apply put_smallVolume before
  intro _
  have bound := before b old
  simp only [smallPart_cons_other _ other, List.sum_cons]
  linarith

theorem dispatch_small_target_origin {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice) (small : choice.target.smallBin = true) :
    (s.tag choice.bin).exactContents = true ∨
      ((s.tag choice.bin).smallBin = true ∧ (classify ε x = .small ∨ classify ε x = .half)) := by
  unfold dispatch at found
  rw [runQueries_append] at found
  cases first : runQueries ε s x (stepOneQueries ε s (classify ε x) x) with
  | some c =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst c
    have none := stepOne_noSmall _ choice first
    rw [none] at small
    contradiction
  | none =>
    simp only [first, Option.orElse_none] at found
    obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
    obtain ⟨_, eligible, target, _⟩ := runQuery_spec ε s x query choice selected
    cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at member
    all_goals try (split_ifs at member)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    all_goals rcases member with rfl | rfl | rfl
    all_goals dsimp only at target eligible
    all_goals rw [target] at small
    all_goals try (split_ifs at small)
    all_goals cases old : s.tag choice.bin <;> simp_all [Tag.smallBin, Tag.exactContents]

theorem dispatch_smallVolume {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (before : SmallVolumeInvariant ε s) (exactBins : ExactBins s)
    (nonneg : 0 ≤ x) (choice : Choice m) (found : dispatch ε s x = some choice) :
    SmallVolumeInvariant ε (put s choice.bin x choice.target) := by
  by_cases small : choice.target.smallBin = true
  · rcases dispatch_small_target_origin choice found small with exactTag | ⟨old, kind | kind⟩
    · exact put_smallVolume_exact before exactBins _ _ exactTag
    · have size := classify_range ε x
      rw [kind] at size
      exact put_smallVolume_small before _ _ old size nonneg
    · have size := classify_range ε x
      rw [kind] at size
      exact put_smallVolume_other before _ _ old (half_not_small hε size)
  · exact put_smallVolume_removed before _ _ (Bool.eq_false_iff.mpr small)

end BinStretching.Starting
