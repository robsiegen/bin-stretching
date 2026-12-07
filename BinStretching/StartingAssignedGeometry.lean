module

public import BinStretching.StartingAssignedCapacity

/-! # The starting phase's assigned loads satisfy the fill-up geometry -/

@[expose] public section

namespace BinStretching.Starting

theorem unused_assigned_bounds {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (b : Fin m)
    (unused : (s.tag b).fillUpUnused = true) :
    s.assigned b ≤ 8 - 8 * ε ∧ (s.tag b ≠ .quarterTwo → s.assigned b ≤ 6 - 6 * ε) := by
  have contents := ready.contents b
  have upper := ready.upper b
  cases tag : s.tag b <;> simp only [tag, Tag.fillUpUnused] at unused
  all_goals try contradiction
  · rw [ready.empty_assigned b tag]
    constructor
    · linarith [hε.2]
    · intro _; linarith [hε.2]
  · rw [tag] at contents
    have bound := contents.2.2
    have assigned := upper (by simp [tag])
    constructor
    · linarith [hε.2]
    · intro _; linarith
  · rw [tag] at contents
    have bound := contents.quarterOne_level
    have assigned := upper (by simp [tag])
    constructor <;> intros <;> linarith [bound.2, hε.2]
  · rw [tag] at contents
    have bound := contents.quarterTwo_level
    have assigned := upper (by simp [tag])
    exact ⟨by linarith [bound.2], fun no => False.elim (no rfl)⟩

theorem unused_clipped_assigned {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (exactBins : ExactBins s) (hε : Admissible ε) (b : Fin m)
    (unused : (s.tag b).fillUpUnused = true) :
    max (s.assigned b) (6 - 6 * ε) = max (s.physical b).sum (6 - 6 * ε) := by
  by_cases pair : s.tag b = .quarterTwo
  · rw [(exactBins b (by simp [pair, Tag.exactContents])).2]
  · rw [max_eq_right ((unused_assigned_bounds ready hε b unused).2 pair),
      max_eq_right ((unused_physical_bounds ready exactBins hε b unused).2 pair)]

theorem accountingLevel_assigned {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (exactBins : ExactBins s) (b : Fin m)
    (low : (s.tag b).lowStart = true) : s.assigned b ≤ accountingLevel ε s b := by
  cases tag : s.tag b <;> simp only [tag, Tag.lowStart] at low
  all_goals try contradiction
  · simpa only [accountingLevel, tag] using (le_max_right (4 - 4 * ε) (s.assigned b))
  · rw [(exactBins b (by simp [tag, Tag.exactContents])).2]
    exact accountingLevel_physical ready exactBins b (by simp [tag, Tag.lowStart])

noncomputable def fillUpAssigned {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : ℝ :=
  s.assigned (packingEquiv ε s b)

theorem Result.assigned_geometry {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) :
    FillUpPolicy.Geometry ε (fillUpAssigned ε result.final) (result.orderedCredit hε).first
      (fillUpUnused ε result.final) (fillUpClasses ε result.final) := by
  have ready := result.history.state.ready
  have physical := result.geometry hε
  have unused (b : Fin m) (member : b ∈ fillUpUnused ε result.final) :
      (result.final.tag (packingEquiv ε result.final b)).fillUpUnused = true := by
    simpa [fillUpUnused, unusedBins, selected] using member
  have pair (b : Fin m) : b ∈ (fillUpClasses ε result.final).pairs ↔
      result.final.tag (packingEquiv ε result.final b) = .quarterTwo := by
    simp [fillUpClasses, FillUpPolicy.Classes.fromAccountingOrder, selected]
  refine { physical with
    nonneg := fun b => ready.account.1 _
    initialBound := ?_
    countedBound := ?_
    otherBound := ?_
    emptyZero := ?_
    lowBound := ?_
    clippedOrder := ?_ }
  · intro b member
    exact (unused_assigned_bounds ready hε _ (unused b member)).1
  · intro b member
    by_cases isPair : b ∈ (fillUpClasses ε result.final).pairs
    · have eq := (result.exactBins (packingEquiv ε result.final b) (by simp [(pair b).mp isPair, Tag.exactContents])).2
      simpa only [fillUpAssigned, eq, fillUpInitial] using physical.countedBound b member
    · have zero : (result.orderedCredit hε).first b = 0 := by
        rw [Result.orderedCredit, reindexCredit_first]
        simp [Result.credit,
          RuleOne.Controller.InitialCredit.first, initialCredit, selected, (pair b).not.mp isPair]
      rw [zero, sub_zero]
      exact (unused_assigned_bounds ready hε _ (unused b member)).2 ((pair b).not.mp isPair)
  · intro b member notPair
    exact (unused_assigned_bounds ready hε _ (unused b member)).2 ((pair b).not.mp notPair)
  · intro b member
    apply ready.empty_assigned
    simpa [fillUpClasses, FillUpPolicy.Classes.fromAccountingOrder, selected] using member
  · intro b member
    apply accountingLevel_assigned ready result.exactBins
    simpa [fillUpClasses, FillUpPolicy.Classes.fromAccountingOrder, selected] using member
  · intro a ha b hb order
    change max (result.final.assigned _) _ ≤ max (result.final.assigned _) _
    rw [unused_clipped_assigned ready result.exactBins hε _ (unused b hb),
      unused_clipped_assigned ready result.exactBins hε _ (unused a ha)]
    exact physical.clippedOrder a ha b hb order

end BinStretching.Starting
