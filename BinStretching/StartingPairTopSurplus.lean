module

public import BinStretching.StartingPairOnlyExhaustion

/-! # The initial quarter donors pay the three remaining unfinished-group weight units -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def liveNonpair {m : ℕ} (ε : ℝ) (s : State m) : Finset (Fin (liveBins ε s).card) :=
  liveUnused ε s \ (liveClasses ε s).pairs

theorem livePairs_initial {m : ℕ} (ε : ℝ) (s : State m) : (liveClasses ε s).pairs ⊆ liveUnused ε s := by
  intro b pair
  rw [mem_liveUnused, (mem_liveClasses_pairs _ _ _).mp pair]
  rfl

theorem livePairs_count {m : ℕ} (ε : ℝ) (s : State m) :
    (liveClasses ε s).pairs.card = tagCount s.tag .quarterTwo := by
  rw [liveClasses_pairs_card]
  change (pullBins (packingEquiv ε s) (selected s.tag (· == Tag.quarterTwo))).card = _
  rw [card_pullBins]
  exact selected_card _ _

theorem liveNonpair_count {m : ℕ} (ε : ℝ) (s : State m) :
    (liveNonpair ε s).card + tagCount s.tag .quarterTwo = (unusedBins s).card := by
  rw [← livePairs_count ε s]
  have split := Finset.card_sdiff_add_card_eq_card (livePairs_initial ε s)
  change (liveNonpair ε s).card + _ = (liveUnused ε s).card at split
  rw [liveUnused_card] at split
  change (liveNonpair ε s).card + _ = (pullBins (packingEquiv ε s) (unusedBins s)).card at split
  simpa only [card_pullBins] using split

theorem Result.pair_top_surplus {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε)
    (pairs : 0 < tagCount result.final.tag .quarterTwo) :
    4 * m + 3 ≤ (result.consumed.map (topWeight ε)).sum + 4 * (liveNonpair ε result.final).card := by
  have weights := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    top_units_bound hε result.history.state.ready.contents (result.frozen_top_weight hε)
      (result.no_source_with_quarters hε (Or.inr pairs)) b)
  rw [result.virtual_weight] at weights
  have ledger := top_units_donor_ledger result.final.tag
  have balanced := result.history.state.balanced
  have q2 := q2_decomposition result.final.tag
  have positive : 0 < (quarterCounts result.final.tag).q2 := by omega
  have donors := balanced.2.2 positive
  have half := balanced.1
  have exceptions := result.middle_exceptions
  have noBig : tagCount result.final.tag .quarterBig = 0 := by
    rcases result.history.priority with none | none
    · omega
    · exact none
  have partition := class_count_partition result.final
  have remainder := liveNonpair_count ε result.final
  omega

theorem Result.noLow_nonpair_targets {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (noLow : outside fill.final.prepared.state.base.physical.pool ∩ (liveClasses ε result.final).lowKinds = ∅)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool) :
    (∀ b ∈ liveNonpair ε result.final, barrier < b) ∧
      liveNonpair ε result.final ⊆ fill.final.prepared.state.base.physical.pool.touched := by
  have pair := result.noLow_outside_pairs hε initialΦ fill exhausted noLow witness
  have onlyPairs := result.noLow_fresh_pairs hε initialΦ fill exhausted noLow
  have steps := (fill.final.prepared.run.toMethodRun.invariants hε).1.invariants.1.from_initial.pool_steps
  constructor
  · intro b member
    obtain ⟨unused, nonpair⟩ := Finset.mem_sdiff.mp member
    exact livePair_before_nonpair result.history.state.ready hε barrier b pair unused nonpair
  · intro b member
    obtain ⟨unused, nonpair⟩ := Finset.mem_sdiff.mp member
    by_contra untouched
    exact nonpair (onlyPairs (Finset.mem_sdiff.mpr ⟨steps.untouched_unused b unused untouched, untouched⟩))

end BinStretching.Starting
