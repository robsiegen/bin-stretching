module

public import BinStretching.StartingPairTopSurplus
public import BinStretching.FillUpTargetTopWeight

/-! # The pair-only exhausted execution saturates top weight -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

theorem Result.noLow_top_saturation {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (noLow : outside fill.final.prepared.state.base.physical.pool ∩ (liveClasses ε result.final).lowKinds = ∅) :
    4 * m ≤ (result.consumed.map (topWeight ε)).sum + (fill.consumed.map (topWeight ε)).sum := by
  obtain ⟨barrier, witness⟩ := Finset.card_pos.mp (show 0 < (outside fill.final.prepared.state.base.physical.pool).card by
    have bound := fill.guarantees.outsideReserve; omega)
  have pair := result.noLow_outside_pairs hε initialΦ fill exhausted noLow witness
  have pairs : 0 < tagCount result.final.tag .quarterTwo := by
    rw [← livePairs_count ε result.final]
    exact Finset.card_pos.mpr ⟨barrier, pair⟩
  have surplus := result.pair_top_surplus hε pairs
  have targets := result.noLow_nonpair_targets hε initialΦ fill exhausted noLow barrier witness
  have paid := fill.target_top_weight barrier witness (liveNonpair ε result.final) targets.1
    Finset.sdiff_subset targets.2
  omega

end BinStretching.Starting
