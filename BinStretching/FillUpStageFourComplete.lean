module

public import BinStretching.FillUpStageFourExclusion
public import BinStretching.FillUpStageFourMarkedPotential

/-! # Both Stage-4 beta branches are excluded for a concrete large execution

A surviving low-class outside witness remains explicit. Under that premise,
this module proves physical completion of the original input, including
preservation of every frozen bin.
-/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.stageFour_execution_size_bound {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (trigger : Trigger ε checkpoint.final) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε checkpoint.final)
      ((checkpoint.transitionResult trigger).liveCredit hε) initialΦ ε
      (liveUnused ε checkpoint.final) (liveClasses ε checkpoint.final) future
      (checkpoint.transitionResult trigger).liveOrder)
    (feasible : ListFeasible m (checkpoint.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε checkpoint.final) fill.final.prepared.state)
    (four : fill.final.prepared.state.base.table.stage = .four)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 91 ≤ m - count checkpoint.final.tag Tag.heavyComplete) :
    (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete ≤ 796700 := by
  by_cases lowBeta : (fillUpClasses ε checkpoint.final).betaInitial ≤ (9 - ε) / 2
  · exact checkpoint.stageFour_low_execution_size_bound hε trigger initialΦ fill feasible
      exhausted four lowBeta barrier witness kind large
  have highBeta := lt_of_not_ge lowBeta
  let result := checkpoint.transitionResult trigger
  have potential := result.fillUp_stageFour_marked_potential hε initialΦ fill feasible exhausted
    four barrier witness kind large
  change 56 * (tagCount checkpoint.final.tag .empty : ℝ) ≤
    15 * ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete) + 611 at potential
  have cover : ((lowLevelBins ε checkpoint.final).card : ℝ) ≤ tagCount checkpoint.final.tag .empty := by
    exact_mod_cast lowLevel_le_marked_of_highBeta checkpoint.history.state.ready hε highBeta
  have low := count_positive checkpoint.final.tag Tag.lowStart (liveAddress ε checkpoint.final barrier)
    ((mem_liveClasses_lowKinds _ _ _).mp kind)
  have geometry := checkpoint.lowLevel_count hε low
  have scaled := mul_le_mul_of_nonneg_left cover (show 0 ≤ 3 * (1 + 7 * ε) by linarith [hε.1])
  have finite := stageFour_finite_error hε
    ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete)
    (tagCount checkpoint.final.tag .empty) (tagCount checkpoint.final.tag .empty) 611 0 4028
    (by simp) (by nlinarith [hε.1]) (by linarith only [potential])
  have mass : (0 : ℝ) ≤ (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by
    have bound : (count checkpoint.final.tag Tag.heavyComplete : ℝ) ≤ m := by
      exact_mod_cast count_le_bins checkpoint.final.tag Tag.heavyComplete
    linarith
  have lower := mul_le_mul_of_nonneg_right (show (3 : ℝ) / 10 ≤ 21 - 621 * ε by linarith [hε.2]) mass
  have coefficient : 21 + 19 * ε ≤ 22 := by linarith [hε.2]
  nlinarith

theorem Checkpoint.toFillUp_finishes_stageFour {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final)
    (four : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage = .four)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 796700 < m - count checkpoint.final.tag Tag.heavyComplete) :
    ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).remaining = [] := by
  by_contra unfinished
  have bound := checkpoint.stageFour_execution_size_bound hε trigger _ _
    (by simpa only [Checkpoint.transitionResult, ← checkpoint.inputSplit] using feasible)
    (((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).exhausted_if_unpacked unfinished)
    four barrier witness kind (by omega)
  have heavy := count_le_bins checkpoint.final.tag Tag.heavyComplete
  have largeReal : (796700 : ℝ) < (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by
    have nat : 796700 + count checkpoint.final.tag Tag.heavyComplete < m := by omega
    have real : (796700 : ℝ) + count checkpoint.final.tag Tag.heavyComplete < m := by exact_mod_cast nat
    linarith
  linarith

/-- The original physical input is packed, with all frozen bins unchanged. -/
theorem Checkpoint.stageFour_completion {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final)
    (four : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage = .four)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 796700 < m - count checkpoint.final.tag Tag.heavyComplete) :
    checkpoint.FrozenSafeCompletion := by
  have finished := checkpoint.toFillUp_finishes_stageFour hε feasible trigger four barrier witness kind large
  let handoff := (checkpoint.transitionResult trigger).handoff hε feasible trigger
  have certificate := handoff.complete_if_finished finished
  exact ⟨handoff.physical, certificate.1, certificate.2.1, certificate.2.2.1,
    certificate.2.2.2, handoff.frozen⟩

end BinStretching.Starting
