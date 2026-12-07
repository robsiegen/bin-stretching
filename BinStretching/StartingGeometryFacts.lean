module

public import BinStretching.StartingSort
public import BinStretching.FillUpGeometry
public import BinStretching.FillUpMarking

/-! # Physical load bounds for the bins available at the transition -/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

noncomputable def accountingLevel {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : ℝ :=
  match s.tag b with
  | .small => max (4 - 4 * ε) (s.assigned b)
  | .quarterOne | .quarterBig | .quarterOneFive => originalQuarter ε s b
  | .quarterTwo | .quarterTwoFive => 6 - 6 * ε
  | .halfBare | .halfSmall | .halfQuarter | .large | .niceOne | .niceTwo | .niceThree => 6 + 4 * ε
  | .empty => 0
  | _ => s.assigned b

theorem accountingLevel_physical {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (exactBins : ExactBins s) (b : Fin m) (low : (s.tag b).lowStart = true) :
    (s.physical b).sum ≤ accountingLevel ε s b := by
  cases tag : s.tag b <;> simp only [tag, Tag.lowStart] at low
  all_goals try contradiction
  · simp only [accountingLevel, tag]
    exact (ready.account.2.2 b (by simp [tag])).trans (le_max_right _ _)
  · have origin := originalQuarter_spec ready b (by simp [tag, Tag.q1])
    rw [tag] at origin
    have exactBin := exactBins b (by simp [tag, Tag.exactContents])
    simp only [accountingLevel, tag]
    rw [exactBin.1.sum_eq, origin.2, List.sum_singleton]

theorem Ready.physical_nonneg {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s) (b : Fin m) :
    0 ≤ (s.physical b).sum := List.sum_nonneg (ready.physical.1 b)

theorem empty_physical {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (exactBins : ExactBins s) (b : Fin m) (empty : s.tag b = .empty) : (s.physical b).sum = 0 := by
  have contents := ready.contents b
  rw [empty] at contents
  have exactBin := exactBins b (by simp [empty, Tag.exactContents])
  rw [exactBin.1.sum_eq, show s.virtual b = [] from contents, List.sum_nil]

theorem unused_physical_bounds {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (exactBins : ExactBins s) (hε : Admissible ε) (b : Fin m) (unused : (s.tag b).fillUpUnused = true) :
    (s.physical b).sum ≤ 8 - 8 * ε ∧ (s.tag b ≠ .quarterTwo → (s.physical b).sum ≤ 6 - 6 * ε) := by
  have contents := ready.contents b
  have upper := ready.upper b
  have physical := ready.account.2.2 b
  cases tag : s.tag b <;> simp only [tag, Tag.fillUpUnused] at unused
  all_goals try contradiction
  · rw [empty_physical ready exactBins b tag]
    constructor
    · linarith [hε.2]
    · intro _; linarith [hε.2]
  · rw [tag] at contents
    have bound := contents.2.2
    have assigned := upper (by simp [tag])
    have actual := physical (by simp [tag])
    constructor
    · linarith [hε.2]
    · intro _; linarith
  · rw [tag] at contents
    have bound := contents.quarterOne_level
    have assigned := upper (by simp [tag])
    have actual := physical (by simp [tag])
    constructor
    · linarith [bound.2, hε.2]
    · intro _; linarith [bound.2, hε.2]
  · rw [tag] at contents
    have bound := contents.quarterTwo_level
    have assigned := upper (by simp [tag])
    have actual := physical (by simp [tag])
    exact ⟨by linarith [bound.2], fun no => False.elim (no rfl)⟩

theorem accountingLevel_empty {m : ℕ} {ε : ℝ} {s : State m} (b : Fin m) (empty : s.tag b = .empty) :
    accountingLevel ε s b = 0 := by simp [accountingLevel, empty]

theorem accountingLevel_unused_other {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (b : Fin m) (unused : (s.tag b).fillUpUnused = true)
    (notPair : s.tag b ≠ .quarterTwo) : accountingLevel ε s b ≤ 6 - 6 * ε := by
  have contents := ready.contents b
  cases tag : s.tag b <;> simp only [tag, Tag.fillUpUnused] at unused
  all_goals try contradiction
  · rw [accountingLevel_empty b tag]; linarith [hε.2]
  · rw [tag] at contents
    have upper := ready.upper b (by simp [tag])
    simp only [accountingLevel, tag]
    exact max_le (by linarith [hε.2]) (upper.trans contents.2.2)
  · have origin := originalQuarter_spec ready b (by simp [tag, Tag.q1])
    simp only [accountingLevel, tag]
    linarith [origin.1.2, hε.2]

theorem accountingLevel_nonempty {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (b : Fin m) (unused : (s.tag b).fillUpUnused = true)
    (nonempty : s.tag b ≠ .empty) : 0 < accountingLevel ε s b := by
  cases tag : s.tag b <;> simp only [tag, Tag.fillUpUnused] at unused
  all_goals try contradiction
  · simp only [accountingLevel, tag]
    exact lt_of_lt_of_le (by linarith [hε.2]) (le_max_left _ _)
  · simp only [accountingLevel, tag]
    exact (originalQuarter_spec ready b (by simp [tag, Tag.q1])).1.quarter_positive
  · simp only [accountingLevel, tag]; linarith [hε.2]

noncomputable def packingScore {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : ℝ :=
  match s.tag b with
  | .quarterTwo => 300 + (s.physical b).sum
  | .small => 200 + accountingLevel ε s b
  | .quarterOne => 100 + accountingLevel ε s b
  | .empty => 0
  | _ => 400 + (s.physical b).sum

theorem packingScore_clipped_order {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (exactBins : ExactBins s) (hε : Admissible ε) (a b : Fin m)
    (aUnused : (s.tag a).fillUpUnused = true) (bUnused : (s.tag b).fillUpUnused = true)
    (order : packingScore ε s b ≤ packingScore ε s a) :
    max (s.physical b).sum (6 - 6 * ε) ≤ max (s.physical a).sum (6 - 6 * ε) := by
  by_cases pair : s.tag b = .quarterTwo
  · have nonneg := ready.physical_nonneg b
    simp only [packingScore, pair] at order
    by_cases otherPair : s.tag a = .quarterTwo
    · simp only [otherPair] at order
      exact max_le_max (by linarith) le_rfl
    · have bound := accountingLevel_unused_other ready hε a aUnused otherPair
      cases tag : s.tag a <;> simp only [tag, Tag.fillUpUnused] at aUnused
      all_goals try contradiction
      all_goals simp only [tag] at order
      all_goals linarith [hε.1]
  · rw [max_eq_right ((unused_physical_bounds ready exactBins hε b bUnused).2 pair)]
    exact le_max_right _ _

theorem packingScore_empty_suffix {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (a b : Fin m) (empty : s.tag a = .empty) (unused : (s.tag b).fillUpUnused = true)
    (order : packingScore ε s b ≤ packingScore ε s a) : s.tag b = .empty := by
  simp only [packingScore, empty] at order
  by_contra nonempty
  have positive := accountingLevel_nonempty ready hε b unused nonempty
  have physical := ready.physical_nonneg b
  cases tag : s.tag b <;> simp only [tag, Tag.fillUpUnused] at unused
  all_goals try contradiction
  all_goals simp only [tag] at order
  all_goals linarith

noncomputable def accountingScore {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : ℝ :=
  (if (s.tag b).exceptional then 500 else if s.tag b = .niceThree then 400 else
    if (s.tag b).q2 then 300 else if s.tag b = .small then 200 else 100) + accountingLevel ε s b

end BinStretching.Starting
