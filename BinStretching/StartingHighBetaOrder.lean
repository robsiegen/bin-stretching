module

public import BinStretching.StartingMarkingOrder

/-! # Unmarked regular bins have accounting level at least the initial beta -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy
attribute [local instance] Classical.propDecidable

noncomputable def originalMarks {m : ℕ} (ε : ℝ) (s : State m) : Finset (Fin m) :=
  pullBins (packingEquiv ε s).symm (fillUpClasses ε s).marked

@[simp] theorem mem_originalMarks {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) :
    b ∈ originalMarks ε s ↔ (packingEquiv ε s).symm b ∈ (fillUpClasses ε s).marked :=
  mem_pullBins _ _ _

theorem originalMarks_regular {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m)
    (marked : b ∈ originalMarks ε s) : (s.tag b).regular = true := by
  rw [mem_originalMarks] at marked
  have regular := (orderedAccounting_mem ε s ((packingEquiv ε s).symm b)).mp
    (List.mem_of_mem_drop ((markRightmost_spec _ _ _).mp marked))
  simpa only [Equiv.apply_symm_apply] using regular

theorem originalMarks_count {m : ℕ} (ε : ℝ) (s : State m) :
    (originalMarks ε s).card = min (tagCount s.tag .empty) (count s.tag Tag.regular) := by
  rw [originalMarks, card_pullBins, fillUpClasses_marked_count]

theorem lowLevel_originalMarks {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε s).betaInitial) :
    lowLevelBins ε s ⊆ originalMarks ε s := by
  intro b low
  rw [mem_originalMarks]
  apply lowLevel_marked_of_highBeta ready hε highBeta
  simpa only [mem_pullBins, Equiv.apply_symm_apply] using low

theorem fillUpClasses_beta_bound {m : ℕ} {ε : ℝ} (s : State m) (hε : Admissible ε) :
    (fillUpClasses ε s).betaInitial ≤ 6 - 6 * ε :=
  markedBeta_bound hε _ _

theorem unmarked_accounting_lower {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε s).betaInitial)
    (b : Fin m) (regular : (s.tag b).regular = true) (unmarked : b ∉ originalMarks ε s) :
    (fillUpClasses ε s).betaInitial ≤ accountingLevel ε s b := by
  have high : (9 - ε) / 2 < accountingLevel ε s b := by
    by_contra no
    exact unmarked (lowLevel_originalMarks ready hε highBeta
      ((mem_lowLevelBins _ _ _).mpr ⟨regular, le_of_not_gt no⟩))
  rw [mem_originalMarks] at unmarked
  have cap := fillUpClasses_beta_bound s hε
  by_cases small : s.tag b = .small
  · have nonempty : (fillUpClasses ε s).marked.Nonempty := by
      by_contra no
      have empty := Finset.not_nonempty_iff_eq_empty.mp no
      change (9 - ε) / 2 < markedBeta ε _ (fillUpClasses ε s).marked at highBeta
      rw [empty, markedBeta_empty] at highBeta
      linarith [hε.1]
    change markedBeta ε _ (fillUpClasses ε s).marked ≤ _
    rw [markedBeta_nonempty _ _ _ nonempty]
    apply (min_le_right _ _).trans
    apply Finset.sup'_le
    intro a marked
    have kinds := marked_classification_of_low_unmarked ready hε ((packingEquiv ε s).symm b) a
      (by simp [small, Tag.lowStart]) unmarked marked
    rcases kinds with otherSmall | single
    · have order := unmarked_before_marked ε s ((packingEquiv ε s).symm b) a
        (by simpa only [Equiv.apply_symm_apply] using regular) unmarked marked
      have score : accountingScore ε s (packingEquiv ε s a) ≤ accountingScore ε s b := by
        rcases order with strict | ⟨same, _⟩
        · simpa only [Equiv.apply_symm_apply] using strict.le
        · simpa only [Equiv.apply_symm_apply] using same.symm.le
      simp only [accountingScore, otherSmall, small, Tag.exceptional, Tag.q2,
        Bool.false_eq_true, reduceCtorEq, ite_false, ite_true] at score
      linarith
    · have bound := accountingLevel_single ready (packingEquiv ε s a) single
      linarith [bound.2.2, hε.1]
  · have single : (s.tag b).q1 ≠ true := by
      intro yes
      have bounds := accountingLevel_single ready b yes
      linarith [bounds.2.2, hε.1]
    have lower : 6 - 6 * ε ≤ accountingLevel ε s b := by
      cases tag : s.tag b <;> simp only [tag, Tag.regular, Tag.q1] at regular single
      all_goals try contradiction
      all_goals simp only [accountingLevel, tag]
      all_goals linarith [hε.1]
    exact cap.trans lower

end BinStretching.Starting
