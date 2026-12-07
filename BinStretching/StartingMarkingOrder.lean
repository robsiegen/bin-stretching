module

public import BinStretching.StartingLowPartition
public import BinStretching.FillUpMarkingOrder

/-! # Accounting-order separation and the high-beta initial marks -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy
attribute [local instance] Classical.propDecidable

theorem orderedAccounting_ordered {m : ℕ} (ε : ℝ) (s : State m) :
    (orderedAccounting ε s).Pairwise (loadOrder (fun b => accountingScore ε s (packingEquiv ε s b))) :=
  (sortedBins_ordered _).filter _

theorem unmarked_before_marked {m : ℕ} (ε : ℝ) (s : State m) (a b : Fin m)
    (regular : (s.tag (packingEquiv ε s a)).regular = true)
    (unmarked : a ∉ (fillUpClasses ε s).marked) (marked : b ∈ (fillUpClasses ε s).marked) :
    loadOrder (fun b => accountingScore ε s (packingEquiv ε s b)) a b := by
  exact markRightmost_unmarked_before _ _ _ (orderedAccounting_ordered ε s) a b
    ((orderedAccounting_mem _ _ _).mpr regular) unmarked marked

theorem accountingScore_low_bound {m : ℕ} {ε : ℝ} (s : State m) (hε : Admissible ε)
    (b : Fin m) (low : b ∈ lowLevelBins ε s) : accountingScore ε s b ≤ 200 + (9 - ε) / 2 := by
  obtain ⟨regular, level⟩ := (mem_lowLevelBins _ _ _).mp low
  cases tag : s.tag b <;> simp only [tag, Tag.regular] at regular
  all_goals try contradiction
  all_goals simp only [accountingScore, tag, Tag.exceptional, Tag.q2, Bool.false_eq_true, reduceCtorEq,
    ite_false, ite_true]
  all_goals first
    | linarith
    | (simp only [accountingLevel, tag] at level; linarith [hε.1, hε.2])

theorem accountingScore_high_bound {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (b : Fin m)
    (regular : (s.tag b).regular = true) (high : (9 - ε) / 2 < accountingLevel ε s b) :
    200 + (9 - ε) / 2 < accountingScore ε s b := by
  have notSingle : (s.tag b).q1 ≠ true := by
    intro single
    have bound := accountingLevel_single ready b single
    linarith [bound.2.2, hε.1]
  have offset : 200 + accountingLevel ε s b ≤ accountingScore ε s b := by
    cases tag : s.tag b <;> simp only [tag, Tag.regular, Tag.q1] at regular notSingle
    all_goals try contradiction
    all_goals simp only [accountingScore, tag, Tag.exceptional, Tag.q2, Bool.false_eq_true, reduceCtorEq,
      ite_false, ite_true]
    all_goals linarith
  linarith

theorem lowLevel_marked_of_highBeta {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε s).betaInitial) :
    pullBins (packingEquiv ε s) (lowLevelBins ε s) ⊆ (fillUpClasses ε s).marked := by
  have nonempty : (fillUpClasses ε s).marked.Nonempty := by
    by_contra no
    have empty := Finset.not_nonempty_iff_eq_empty.mp no
    change (9 - ε) / 2 < markedBeta ε _ (fillUpClasses ε s).marked at highBeta
    rw [empty, markedBeta_empty] at highBeta
    linarith [hε.1]
  have beta := markedBeta_nonempty ε (fun b => accountingLevel ε s (packingEquiv ε s b))
    (fillUpClasses ε s).marked nonempty
  change (fillUpClasses ε s).betaInitial = _ at beta
  rw [beta] at highBeta
  obtain ⟨b, marked, high⟩ := (Finset.lt_sup'_iff nonempty).mp (highBeta.trans_le (min_le_right _ _))
  have regular := (orderedAccounting_mem ε s b).mp
    (List.mem_of_mem_drop ((markRightmost_spec _ _ _).mp marked))
  have highScore := accountingScore_high_bound ready hε (packingEquiv ε s b) regular high
  intro a low
  have original := (mem_pullBins _ _ _).mp low
  have lowScore := accountingScore_low_bound s hε (packingEquiv ε s a) original
  by_contra unmarked
  have order := unmarked_before_marked ε s a b ((mem_lowLevelBins _ _ _).mp original).1 unmarked marked
  rcases order with strict | ⟨same, _⟩ <;> linarith

theorem lowLevel_le_marked_of_highBeta {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε s).betaInitial) :
    (lowLevelBins ε s).card ≤ tagCount s.tag .empty := by
  have bound := Finset.card_le_card (lowLevel_marked_of_highBeta ready hε highBeta)
  rw [card_pullBins, fillUpClasses_marked_count] at bound
  exact bound.trans (min_le_left _ _)

theorem accountingScore_lowStart {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m)
    (low : (s.tag b).lowStart = true) : accountingScore ε s b = packingScore ε s b := by
  cases tag : s.tag b <;> simp_all [Tag.lowStart, accountingScore, packingScore, Tag.exceptional, Tag.q2]

theorem accountingLevel_lowStart_bound {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (b : Fin m)
    (low : (s.tag b).lowStart = true) : accountingLevel ε s b ≤ 6 - 6 * ε := by
  apply accountingLevel_unused_other ready hε
  · cases tag : s.tag b <;> simp_all [Tag.lowStart, Tag.fillUpUnused]
  · intro pair; simp [pair, Tag.lowStart] at low

theorem accountingScore_lowStart_bound {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (b : Fin m)
    (low : (s.tag b).lowStart = true) : accountingScore ε s b ≤ 206 - 6 * ε := by
  have bound := accountingLevel_lowStart_bound ready hε b low
  cases tag : s.tag b <;> simp only [tag, Tag.lowStart] at low
  all_goals try contradiction
  all_goals simp only [accountingScore, tag, Tag.exceptional, Tag.q2, Bool.false_eq_true, reduceCtorEq, ite_false, ite_true]
  all_goals linarith

/-- If a low-class bin is unmarked, every mark is a small or single-quarter bin. -/
theorem marked_classification_of_low_unmarked {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (a b : Fin m)
    (low : (s.tag (packingEquiv ε s a)).lowStart = true)
    (unmarked : a ∉ (fillUpClasses ε s).marked) (marked : b ∈ (fillUpClasses ε s).marked) :
    s.tag (packingEquiv ε s b) = .small ∨ (s.tag (packingEquiv ε s b)).q1 = true := by
  have regular : (s.tag (packingEquiv ε s a)).regular = true := by
    cases tag : s.tag (packingEquiv ε s a) <;> simp_all [Tag.lowStart, Tag.regular]
  have order := unmarked_before_marked ε s a b regular unmarked marked
  have score : accountingScore ε s (packingEquiv ε s b) ≤ accountingScore ε s (packingEquiv ε s a) := by
    rcases order with strict | ⟨same, _⟩
    · exact strict.le
    · exact same.symm.le
  have upper := accountingScore_lowStart_bound ready hε (packingEquiv ε s a) low
  have bRegular := (orderedAccounting_mem ε s b).mp
    (List.mem_of_mem_drop ((markRightmost_spec _ _ _).mp marked))
  have scoreBound := score.trans upper
  cases tag : s.tag (packingEquiv ε s b)
  all_goals simp only [tag, Tag.regular, Tag.q1] at bRegular ⊢
  all_goals try contradiction
  all_goals simp
  all_goals simp only [accountingScore, tag, Tag.exceptional, Tag.q2, Bool.false_eq_true, reduceCtorEq,
    ite_false, ite_true, accountingLevel] at scoreBound
  all_goals linarith [hε.1, hε.2]

end BinStretching.Starting
