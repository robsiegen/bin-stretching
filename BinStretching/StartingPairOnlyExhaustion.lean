module

public import BinStretching.StartingLiveLowBins
public import BinStretching.FillUpComplete
public import BinStretching.FillUpCoverageBarrier

/-! # The only remaining exhaustion has untouched quarter pairs, including the full outside reserve -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

@[simp] theorem mem_liveUnused {m : ℕ} (ε : ℝ) (s : State m) (b : Fin (liveBins ε s).card) :
    b ∈ liveUnused ε s ↔ (s.tag (liveAddress ε s b)).fillUpUnused = true := by
  simp [liveUnused, fillUpUnused, unusedBins, selected, liveAddress]

theorem liveUnused_classification {m : ℕ} (ε : ℝ) (s : State m) (b : Fin (liveBins ε s).card)
    (unused : b ∈ liveUnused ε s) :
    b ∈ (liveClasses ε s).lowKinds ∨ b ∈ (liveClasses ε s).pairs ∨ b ∈ (liveClasses ε s).empty := by
  rw [mem_liveUnused] at unused
  rw [mem_liveClasses_lowKinds, mem_liveClasses_pairs, mem_liveClasses_empty]
  cases tag : s.tag (liveAddress ε s b) <;> simp_all [Tag.fillUpUnused, Tag.lowStart]

theorem livePair_before_nonpair {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε)
    (barrier b : Fin (liveBins ε s).card) (pair : barrier ∈ (liveClasses ε s).pairs)
    (unused : b ∈ liveUnused ε s) (nonpair : b ∉ (liveClasses ε s).pairs) : barrier < b := by
  have pairTag := (mem_liveClasses_pairs _ _ _).mp pair
  have unusedTag := (mem_liveUnused _ _ _).mp unused
  have nonpairTag := (mem_liveClasses_pairs _ _ _).not.mp nonpair
  have bound := accountingLevel_unused_other ready hε _ unusedTag nonpairTag
  have nonnegative := ready.physical_nonneg (liveAddress ε s barrier)
  by_contra no
  have order := sortedEquiv_decreasing (packingScore ε s) (liveIndex ε s b) (liveIndex ε s barrier)
    ((liveIndex ε s).monotone (le_of_not_gt no))
  change packingScore ε s (liveAddress ε s barrier) ≤ packingScore ε s (liveAddress ε s b) at order
  rw [packingScore, pairTag] at order
  cases tag : s.tag (liveAddress ε s b) <;> simp only [tag, Tag.fillUpUnused] at unusedTag
  all_goals try contradiction
  all_goals simp only [packingScore, tag] at order
  all_goals linarith [hε.1]

theorem Result.noLow_outside_pairs {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (noLow : outside fill.final.prepared.state.base.physical.pool ∩ (liveClasses ε result.final).lowKinds = ∅) :
    outside fill.final.prepared.state.base.physical.pool ⊆ (liveClasses ε result.final).pairs := by
  have steps := (fill.final.prepared.run.toMethodRun.invariants hε).1.invariants.1.from_initial.pool_steps
  intro b member
  obtain ⟨⟨unused, untouched⟩, _⟩ := Finset.mem_sdiff.mp member |>.imp_left Finset.mem_sdiff.mp
  rcases liveUnused_classification ε result.final b (steps.unused_subset unused) with low | pair | empty
  · have impossible := Finset.mem_inter.mpr ⟨member, low⟩
    rw [noLow] at impossible
    exact False.elim (Finset.notMem_empty _ impossible)
  · exact pair
  · exact False.elim (untouched (exhausted empty))


theorem Result.noLow_fresh_pairs {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (noLow : outside fill.final.prepared.state.base.physical.pool ∩ (liveClasses ε result.final).lowKinds = ∅) :
    fresh fill.final.prepared.state.base.physical.pool ⊆ (liveClasses ε result.final).pairs := by
  have outsidePairs := result.noLow_outside_pairs hε initialΦ fill exhausted noLow
  obtain ⟨barrier, witness⟩ := Finset.card_pos.mp (show 0 < (outside fill.final.prepared.state.base.physical.pool).card by
    have bound := fill.guarantees.outsideReserve; omega)
  have steps := (fill.final.prepared.run.toMethodRun.invariants hε).1.invariants.1.from_initial.pool_steps
  intro b member
  obtain ⟨unused, untouched⟩ := Finset.mem_sdiff.mp member
  by_contra nonpair
  have beyond := livePair_before_nonpair result.history.state.ready hε barrier b (outsidePairs witness)
    (steps.unused_subset unused) nonpair
  by_cases inside : b ∈ fill.final.prepared.state.base.physical.pool.special
  · have earlier := special_before_outside _ fill.final.settled.1 barrier witness b (Finset.mem_sdiff.mpr ⟨inside, untouched⟩)
    exact (not_lt_of_ge earlier.le) beyond
  · exact nonpair (outsidePairs (Finset.mem_sdiff.mpr ⟨member, inside⟩))

end BinStretching.Starting
