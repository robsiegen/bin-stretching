module

public import BinStretching.FillUpStageFourComplete
public import BinStretching.StartingCheckpointResidual

/-! # The starting-to-fill-up theorem excludes the large Stage-4 witness case -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

/-- A sufficient explicit threshold in the original number of bins. -/
theorem Checkpoint.stageFour_completion_large {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final)
    (four : ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.table.stage = .four)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside ((checkpoint.transitionResult trigger).toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds)
    (large : 50988864 ≤ m) : checkpoint.FrozenSafeCompletion := by
  have low := count_positive checkpoint.final.tag Tag.lowStart (liveAddress ε checkpoint.final barrier)
    ((mem_liveClasses_lowKinds _ _ _).mp kind)
  have mass := checkpoint.residual_positive_fraction hε (by omega) low
  have bins : (50988864 : ℝ) ≤ m := by exact_mod_cast large
  have residual : 796700 < m - count checkpoint.final.tag Tag.heavyComplete := by
    have bound : (796700 : ℝ) < (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by linarith
    have heavy : count checkpoint.final.tag Tag.heavyComplete ≤ m := count_le_bins _ _
    rw [← Nat.cast_sub heavy] at bound
    exact_mod_cast bound
  exact checkpoint.stageFour_completion hε feasible trigger four barrier witness kind residual

/-- Any unresolved exhaustion is in an earlier stage or has no low-class outside witness. -/
noncomputable def Checkpoint.ReducedFillUpExhaustion {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input) : Prop :=
  ∃ trigger : Trigger ε checkpoint.final,
    let fill := (checkpoint.transitionResult trigger).toFillUp hε feasible trigger
    fill.remaining ≠ [] ∧ Exhausted (liveClasses ε checkpoint.final) fill.final.prepared.state ∧
      (fill.final.prepared.state.base.table.stage ≠ .four ∨
        outside fill.final.prepared.state.base.physical.pool ∩ (liveClasses ε checkpoint.final).lowKinds = ∅)



end BinStretching.Starting
