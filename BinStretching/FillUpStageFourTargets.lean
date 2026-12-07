module

public import BinStretching.FillUpLowExhaustion
public import BinStretching.StartingLiveLowBins

/-! # The actual Stage-4 transition covers all usable low-level starting bins -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Result.stageFour_low_witness_high {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (four : result.final.prepared.state.base.table.stage = .four)
    (lowBeta : classes.betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ classes.lowKinds) : (9 - ε) / 2 < classes.accounting barrier := by
  obtain ⟨⟨unused, untouched⟩, notSpecial⟩ := Finset.mem_sdiff.mp witness |>.imp_left Finset.mem_sdiff.mp
  by_contra no
  have low : barrier ∈ classes.low ε .three result.final.prepared.state.base.physical.pool :=
    (classes.low_spec _ _ _ _).mpr ⟨unused, untouched, notSpecial, kind,
      (le_of_not_gt no).trans (le_max_right _ _), Or.inr ⟨Or.inl rfl, lowBeta⟩⟩
  rw [result.stageFour_low_empty four] at low
  exact Finset.notMem_empty _ low

theorem Result.stageFour_low_target_touched {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (four : result.final.prepared.state.base.table.stage = .four)
    (lowBeta : classes.betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (target : Finset (Fin m)) (beyond : ∀ b ∈ target, barrier < b)
    (origin : target ⊆ unused) (kinds : target ⊆ classes.lowKinds)
    (levels : ∀ b ∈ target, classes.accounting b ≤ (9 - ε) / 2) :
    target ⊆ result.final.prepared.state.base.physical.pool.touched := by
  have run := result.final.prepared.run.toMethodRun
  have steps := (run.invariants result.assumptions.admissible).1.invariants.1.from_initial.pool_steps
  intro b member
  by_contra untouched
  have unused := steps.untouched_unused b (origin member) untouched
  have notSpecial : b ∉ result.final.prepared.state.base.physical.pool.special := by
    intro inside
    have earlier := special_before_outside _ result.final.settled.1 barrier witness b
      (Finset.mem_sdiff.mpr ⟨inside, untouched⟩)
    exact (not_lt_of_ge earlier.le) (beyond b member)
  have low : b ∈ classes.low ε .three result.final.prepared.state.base.physical.pool :=
    (classes.low_spec _ _ _ _).mpr ⟨unused, untouched, notSpecial, kinds member,
      (levels b member).trans (le_max_right _ _), Or.inr ⟨Or.inl rfl, lowBeta⟩⟩
  rw [result.stageFour_low_empty four] at low
  exact Finset.notMem_empty _ low

end BinStretching.FillUpPolicy

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Result.fillUp_stageFour_low_targets {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (four : fill.final.prepared.state.base.table.stage = .four)
    (lowBeta : (fillUpClasses ε result.final).betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε result.final).lowKinds) :
    (∀ b ∈ liveUsableLow ε result.final, barrier < b) ∧
      liveUsableLow ε result.final ⊆ fill.final.prepared.state.base.physical.pool.touched := by
  have high := fill.stageFour_low_witness_high four lowBeta barrier witness kind
  have beyond := result.liveUsableLow_beyond hε barrier kind high
  refine ⟨beyond, fill.stageFour_low_target_touched four lowBeta barrier witness _ beyond
    (liveUsableLow_initial _ _) (Finset.filter_subset _ _) ?_⟩
  intro b member
  exact (Finset.mem_filter.mp member).2

end BinStretching.Starting
