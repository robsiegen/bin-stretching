module

public import BinStretching.StartingHighBetaOrder

/-! # The unmarked accounting bound with a nonempty marked set -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy
attribute [local instance] Classical.propDecidable

theorem accountingScore_single {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m)
    (single : (s.tag b).q1 = true) : accountingScore ε s b = 100 + accountingLevel ε s b := by
  cases tag : s.tag b <;> simp_all [Tag.q1, accountingScore, Tag.exceptional, Tag.q2]

theorem accountingScore_other_offset {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m)
    (regular : (s.tag b).regular = true) (notSingle : (s.tag b).q1 ≠ true) :
    200 + accountingLevel ε s b ≤ accountingScore ε s b := by
  cases tag : s.tag b <;> simp only [tag, Tag.regular, Tag.q1] at regular notSingle
  all_goals try contradiction
  all_goals simp only [accountingScore, tag, Tag.exceptional, Tag.q2, Bool.false_eq_true,
    reduceCtorEq, ite_false, ite_true]
  all_goals linarith

theorem unmarked_accounting_lower_nonempty {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε)
    (nonempty : (fillUpClasses ε s).marked.Nonempty)
    (b : Fin m) (regular : (s.tag b).regular = true) (unmarked : b ∉ originalMarks ε s) :
    (fillUpClasses ε s).betaInitial ≤ accountingLevel ε s b := by
  rw [mem_originalMarks] at unmarked
  have cap := fillUpClasses_beta_bound s hε
  by_cases lowKind : s.tag b = .small ∨ (s.tag b).q1 = true
  · change markedBeta ε _ (fillUpClasses ε s).marked ≤ _
    rw [markedBeta_nonempty _ _ _ nonempty]
    apply (min_le_right _ _).trans
    apply Finset.sup'_le
    intro a marked
    have order := unmarked_before_marked ε s ((packingEquiv ε s).symm b) a
      (by simpa only [Equiv.apply_symm_apply] using regular) unmarked marked
    have score : accountingScore ε s (packingEquiv ε s a) ≤ accountingScore ε s b := by
      rcases order with strict | ⟨same, _⟩
      · simpa only [Equiv.apply_symm_apply] using strict.le
      · simpa only [Equiv.apply_symm_apply] using same.symm.le
    rcases lowKind with small | single
    · have kinds := marked_classification_of_low_unmarked ready hε ((packingEquiv ε s).symm b) a
        (by simp [small, Tag.lowStart]) unmarked marked
      rcases kinds with otherSmall | otherSingle
      · simp only [accountingScore, otherSmall, small, Tag.exceptional, Tag.q2,
          Bool.false_eq_true, reduceCtorEq, ite_false, ite_true] at score
        linarith
      · have upper := accountingLevel_single ready (packingEquiv ε s a) otherSingle
        have lower := accountingLevel_other_lower hε b regular (by simp [small, Tag.q1])
        exact upper.2.2.trans lower
    · have aRegular := (orderedAccounting_mem ε s a).mp
        (List.mem_of_mem_drop ((markRightmost_spec _ _ _).mp marked))
      by_cases otherSingle : (s.tag (packingEquiv ε s a)).q1 = true
      · rw [accountingScore_single ε s _ single, accountingScore_single ε s _ otherSingle] at score
        linarith
      · have offset := accountingScore_other_offset ε s _ aRegular otherSingle
        have lower := accountingLevel_other_lower hε _ aRegular otherSingle
        have upper := (accountingLevel_single ready b single).2.2
        rw [accountingScore_single ε s _ single] at score
        linarith
  · have lower : 6 - 6 * ε ≤ accountingLevel ε s b := by
      cases tag : s.tag b <;> simp only [tag, Tag.regular, Tag.q1] at regular lowKind
      all_goals try contradiction
      all_goals simp_all only [false_or, reduceCtorEq]
      all_goals simp only [accountingLevel, tag]
      all_goals linarith [hε.1]
    exact cap.trans lower

end BinStretching.Starting
