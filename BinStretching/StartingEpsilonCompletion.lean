module

public import BinStretching.StartingLargeCompletion
public import BinStretching.FillUpEarlyStageComplete

/-! # The finite physical completion theorem extends to every strict admissible epsilon -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.beforeThree_completion_margin {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (feasible : ListFeasible m input) (trigger : Trigger ε checkpoint.final)
    (early : stageRank ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage ≤ 1)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 64000064 ≤ m) (strict : 0 < 2 - 60 * ε - 6 * ε ^ 2)
    (margin : 10000000 ≤ (2 - 60 * ε - 6 * ε ^ 2) * ((m : ℝ) / 64 - 1)) : checkpoint.FrozenSafeCompletion := by
  have low := count_positive checkpoint.final.tag Tag.lowStart (liveAddress ε checkpoint.final barrier)
    ((mem_liveClasses_lowKinds _ _ _).mp kind)
  have mass := checkpoint.residual_positive_fraction hε (by omega) low
  have bins : (64000064 : ℝ) ≤ m := by exact_mod_cast large
  have residual : 1000000 ≤ m - count checkpoint.final.tag Tag.heavyComplete := by
    have bound : (1000000 : ℝ) ≤ (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by linarith
    have heavy : count checkpoint.final.tag Tag.heavyComplete ≤ m := count_le_bins _ _
    rw [← Nat.cast_sub heavy] at bound
    exact_mod_cast bound
  have paid := mul_le_mul_of_nonneg_left mass.le strict.le
  have finished : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).remaining = [] := by
    by_contra unfinished
    exact checkpoint.beforeThree_no_exhaustion_general hε trigger _ _
      (by simpa only [Checkpoint.transitionResult, ← checkpoint.inputSplit] using feasible)
      (((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).exhausted_if_unpacked unfinished)
      early barrier witness kind residual strict (margin.trans paid)
  let handoff := (checkpoint.transitionResult trigger).handoff hε feasible trigger
  have certificate := handoff.complete_if_finished finished
  exact ⟨handoff.physical, certificate.1, certificate.2.1, certificate.2.2.1,
    certificate.2.2.2, handoff.frozen⟩

theorem Checkpoint.complete_large_margin {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (feasible : ListFeasible m input) (large : 64000064 ≤ m)
    (strict : 0 < 2 - 60 * ε - 6 * ε ^ 2)
    (margin : 10000000 ≤ (2 - 60 * ε - 6 * ε ^ 2) * ((m : ℝ) / 64 - 1)) : checkpoint.FrozenSafeCompletion := by
  rcases checkpoint.resolve_lateStages hε feasible (by omega) with finished | exhaustion
  · exact finished
  obtain ⟨trigger, unfinished, exhausted, earlyOrNoLow⟩ := exhaustion
  by_cases available : (outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool ∩
      (liveClasses ε checkpoint.final).lowKinds).Nonempty
  · obtain ⟨barrier, member⟩ := available
    obtain ⟨witness, kind⟩ := Finset.mem_inter.mp member
    have early : stageRank ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage ≤ 1 := by
      rcases earlyOrNoLow with early | noLow
      · rcases early with one | two
        · simp [one, stageRank]
        · simp [two, stageRank]
      · have member := Finset.mem_inter.mpr ⟨witness, kind⟩
        rw [noLow] at member
        exact False.elim (Finset.notMem_empty _ member)
    exact checkpoint.beforeThree_completion_margin hε feasible trigger early barrier witness kind large strict margin
  · exact checkpoint.noLow_completion hε feasible (by omega)
      ⟨trigger, unfinished, exhausted, Finset.not_nonempty_iff_eq_empty.mp available⟩

end BinStretching.Starting
