module

public import BinStretching.FillUpStageFourPotential
public import BinStretching.FiniteExhaustion
public import BinStretching.StartingTwoPhase

/-! # A finite exclusion theorem for the actual low-beta Stage-4 endpoint

Bin and weight inequalities are derived from the execution. A surviving
low-class outside bin is an explicit premise. The uniform exhaustion
argument handles the alternative by establishing weight saturation.
-/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.stageFour_low_execution_size_bound {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (trigger : Trigger ε checkpoint.final) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε checkpoint.final)
      ((checkpoint.transitionResult trigger).liveCredit hε) initialΦ ε
      (liveUnused ε checkpoint.final) (liveClasses ε checkpoint.final) future
      (checkpoint.transitionResult trigger).liveOrder)
    (feasible : ListFeasible m (checkpoint.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε checkpoint.final) fill.final.prepared.state)
    (four : fill.final.prepared.state.base.table.stage = .four)
    (lowBeta : (fillUpClasses ε checkpoint.final).betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 91 ≤ m - count checkpoint.final.tag Tag.heavyComplete) :
    (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete ≤ 796700 := by
  let result := checkpoint.transitionResult trigger
  have potential := result.fillUp_stageFour_low_potential hε initialΦ fill feasible exhausted
    four lowBeta barrier witness kind
  have cover : (tagCount checkpoint.final.tag .empty : ℝ) ≤
      (lowLevelBins ε checkpoint.final).card := by
    exact_mod_cast result.empty_le_lowLevel_at_exhaustion hε initialΦ fill feasible exhausted
      barrier witness (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind) large lowBeta
  have low : 0 < count checkpoint.final.tag Tag.lowStart := by
    rw [← selected_card]
    apply Finset.card_pos.mpr
    refine ⟨liveAddress ε checkpoint.final barrier, ?_⟩
    simpa only [selected, Finset.mem_filter, Finset.mem_univ, true_and] using
      (mem_liveClasses_lowKinds _ _ _).mp kind
  have geometry := checkpoint.lowLevel_count hε low
  have finite := stageFour_finite_error hε
    ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete)
    (tagCount checkpoint.final.tag .empty) (lowLevelBins ε checkpoint.final).card 611 0 4028
    (by simpa using cover) (by nlinarith [hε.1]) potential
  have mass : (0 : ℝ) ≤ (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by
    have bound : (count checkpoint.final.tag Tag.heavyComplete : ℝ) ≤ m := by
      exact_mod_cast count_le_bins checkpoint.final.tag Tag.heavyComplete
    linarith
  have lower := mul_le_mul_of_nonneg_right (show (3 : ℝ) / 10 ≤ 21 - 621 * ε by linarith [hε.2]) mass
  have coefficient : 21 + 19 * ε ≤ 22 := by linarith [hε.2]
  nlinarith



end BinStretching.Starting
