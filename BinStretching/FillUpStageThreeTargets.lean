module

public import BinStretching.FillUpStageFourTargets
public import BinStretching.FillUpPriorLowExhaustion
public import BinStretching.StartingLiveMarks

/-! # Stage 3A has used every eligible initially marked bin -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Result.stageThree_marked_target_touched {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (three : result.final.prepared.state.base.table.stage = .three)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (target : Finset (Fin m)) (beyond : ∀ b ∈ target, barrier < b)
    (origin : target ⊆ unused) (kinds : target ⊆ classes.lowKinds) (marked : target ⊆ classes.marked)
    (levels : ∀ b ∈ target, classes.accounting b ≤ betaTwo ε classes.betaInitial) :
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
  have low : b ∈ classes.low ε .two result.final.prepared.state.base.physical.pool :=
    (classes.low_spec _ _ _ _).mpr ⟨unused, untouched, notSpecial, kinds member,
      levels b member, Or.inl (marked member)⟩
  rw [result.stageThree_low_empty three] at low
  exact Finset.notMem_empty _ low

end BinStretching.FillUpPolicy

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Result.fillUp_stageThreeA_marked_targets {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (three : fill.final.prepared.state.base.table.stage = .three)
    (lowBeta : (fillUpClasses ε result.final).betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε result.final).lowKinds) :
    barrier ∉ (liveClasses ε result.final).marked ∧
      (∀ b ∈ liveUsableMarked ε result.final, barrier < b) ∧
      liveUsableMarked ε result.final ⊆ fill.final.prepared.state.base.physical.pool.touched := by
  have threshold : (liveClasses ε result.final).betaInitial ≤ betaTwo ε (liveClasses ε result.final).betaInitial := by
    rw [liveClasses_betaInitial, betaTwo, min_eq_left lowBeta]
    exact le_max_right _ _
  have unmarked : barrier ∉ (liveClasses ε result.final).marked := by
    intro marked
    obtain ⟨⟨unused, untouched⟩, notSpecial⟩ := Finset.mem_sdiff.mp witness |>.imp_left Finset.mem_sdiff.mp
    have level := liveMarked_low_level result.history.state.ready hε barrier marked kind
    have low : barrier ∈ (liveClasses ε result.final).low ε .two fill.final.prepared.state.base.physical.pool :=
      ((liveClasses ε result.final).low_spec _ _ _ _).mpr
        ⟨unused, untouched, notSpecial, kind, level.trans threshold, Or.inl marked⟩
    rw [fill.stageThree_low_empty three] at low
    exact Finset.notMem_empty _ low
  have beyond := liveUsableMarked_beyond ε result.final barrier kind unmarked
  refine ⟨unmarked, beyond, fill.stageThree_marked_target_touched three barrier witness _ beyond
    (liveUsableMarked_initial _ _) Finset.inter_subset_right Finset.inter_subset_left ?_⟩
  intro b member
  obtain ⟨marked, low⟩ := Finset.mem_inter.mp member
  exact (liveMarked_low_level result.history.state.ready hε b marked low).trans threshold

end BinStretching.Starting
