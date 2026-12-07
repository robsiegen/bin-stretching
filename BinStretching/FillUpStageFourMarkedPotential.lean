module

public import BinStretching.FillUpStageFourMarks
public import BinStretching.FillUpStageFourPotential

/-! # Stage-4 marked coverage gives the second actual counting potential -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Result.fillUp_stageFour_marked_potential {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (four : fill.final.prepared.state.base.table.stage = .four)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε result.final).lowKinds)
    (large : 91 ≤ m - count result.final.tag Tag.heavyComplete) :
    56 * (tagCount result.final.tag .empty : ℝ) ≤
      15 * ((m : ℝ) - count result.final.tag Tag.heavyComplete) + 611 := by
  obtain ⟨unmarked, beyond, touched⟩ := result.fillUp_stageFour_marked_targets hε initialΦ fill four barrier witness kind
  have joint := result.fillUp_joint_potential hε initialΦ fill feasible exhausted barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind)
    (liveUsableMarked ε result.final) (liveUsableMarked_disjoint_empty _ _) beyond
    (liveUsableMarked_initial _ _) touched
  have enough := result.enough_regular_at_exhaustion hε initialΦ fill feasible exhausted barrier witness
    (liveLowKinds_not_pair _ _ _ kind) (liveLowKinds_not_empty _ _ _ kind) large
  have marks : (liveClasses ε result.final).marked.card = tagCount result.final.tag .empty := by
    rw [liveClasses_marked_card, fillUpClasses_marked_count, min_eq_left enough]
  have sources := fill.source_count_after_stageOne (by simp [four])
  have coverage := result.liveUsableMarked_coverage hε barrier kind unmarked
  rw [marks] at coverage
  have cover : tagCount result.final.tag .empty ≤ fill.final.prepared.state.largeSourceCount +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      (liveUsableMarked ε result.final).card + 17 := by omega
  have coverReal : (tagCount result.final.tag .empty : ℝ) ≤
      (fill.final.prepared.state.largeSourceCount : ℝ) +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      (liveUsableMarked ε result.final).card + 17 := by exact_mod_cast cover
  rw [result.liveClasses_empty_card, fillUpClasses_empty_count] at joint
  linarith

end BinStretching.Starting
