module

public import BinStretching.StartingAnyFillUpHandoff
public import BinStretching.StartingSmallOnline

/-! # A saturated fill-up handoff continues without changing earlier assignments

These lemmas assume weight saturation. They do not depend on a size
threshold or an exhaustion analysis; those establish when to use them.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
open FillUpPolicy RuleOne RuleOne.Controller

section
variable {m : ℕ} {ε initialΦ : ℝ} {input future : List ℝ}
  {result : Starting.Result m ε input} {hε : Admissible ε}
  {fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
    initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder}

def AnyFillUpHandoff.smallState (handoff : AnyFillUpHandoff result hε fill) : SmallOnline.State m :=
  ⟨handoff.physical, fun b => (handoff.physical b).sum + result.final.assigned b - (result.final.physical b).sum⟩

/-- The accounting facts needed by both finite and causal small-item continuations. -/
theorem AnyFillUpHandoff.smallState_invariants (handoff : AnyFillUpHandoff result hε fill) :
    (∀ b, result.final.tag b = .frozen → 12 < handoff.smallState.assigned b) ∧
      (∀ b, result.final.tag b ≠ .frozen → (handoff.physical b).sum ≤ handoff.smallState.assigned b) ∧
      (∑ b, handoff.smallState.assigned b) = (result.consumed ++ fill.consumed.reverse).sum := by
  refine ⟨?_, ?_, ?_⟩
  · intro b fixed
    dsimp only [AnyFillUpHandoff.smallState]
    rw [handoff.frozen b fixed]
    have lower := result.frozen_volume b fixed
    linarith [hε.1]
  · intro b active
    dsimp only [AnyFillUpHandoff.smallState]
    linarith [result.history.state.ready.account.2.2 b active]
  · have sameVolume : (∑ b, result.final.assigned b) = ∑ b, (result.final.physical b).sum :=
      result.history.state.ready.account.2.1
    simp only [AnyFillUpHandoff.smallState, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sameVolume, add_sub_cancel_right]
    rw [← items_sum]
    exact handoff.guarantees.1.sum_eq

theorem AnyFillUpHandoff.weight_saturated_small_run
    (handoff : AnyFillUpHandoff result hε fill) (positive : 0 < m)
    (feasible : ListFeasible m (result.consumed ++ future))
    (saturated : 4 * m ≤ (result.consumed.map (topWeight ε)).sum + (fill.consumed.map (topWeight ε)).sum) :
    PackingRun (fun _ => 18 - 2 * ε) handoff.physical fill.remaining
      (SmallOnline.run positive handoff.smallState fill.remaining).physical ∧
      (∀ b, result.final.tag b = .frozen →
        (SmallOnline.run positive handoff.smallState fill.remaining).physical b = handoff.physical b) := by
  let packed := result.consumed ++ fill.consumed.reverse
  have split : result.consumed ++ future = packed ++ fill.remaining := handoff.input_conserved
  have bound := feasible.paper_weight_bound hε (topWeight ε) (Or.inl rfl)
  rw [split, List.map_append, List.sum_append] at bound
  have packedWeight : 4 * m ≤ (packed.map (topWeight ε)).sum := by
    simpa only [packed, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse] using saturated
  have zero : (fill.remaining.map (topWeight ε)).sum = 0 := by omega
  have sizes : ∀ x ∈ fill.remaining, 0 ≤ x ∧ x ≤ 6 - 2 * ε := by
    intro x member
    have weight := weight_sum_member (topWeight ε) member
    rw [zero] at weight
    exact ⟨(feasible.item_bounds x (split ▸ List.mem_append_right packed member)).1,
      paper_weight_zero_small hε (topWeight ε) (Or.inl rfl) (Nat.eq_zero_of_le_zero weight)⟩
  obtain ⟨frozenHigh, physicalUpper, totalVolume⟩ := handoff.smallState_invariants
  have volume : (∑ b, handoff.smallState.assigned b) + fill.remaining.sum ≤ 12 * (m : ℝ) := by
    rw [totalVolume]
    have total := feasible.volume
    rw [split, List.sum_append] at total
    exact total
  exact SmallOnline.run_spec positive handoff.smallState
    (fun b => result.final.tag b = .frozen) fill.remaining frozenHigh physicalUpper sizes volume



end

end BinStretching.Starting
