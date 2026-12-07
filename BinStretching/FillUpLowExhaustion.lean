module

public import BinStretching.FillUpStageRequests
public import BinStretching.FillUpCoverageBarrier

/-! # The stage-transition low-bin exhaustion certificate survives the run -/

@[expose] public section

namespace BinStretching.FillUpPolicy

theorem Classes.low_subset_of_pool_steps {m : ℕ} (classes : Classes m) (ε : ℝ)
    (stage : FillUpStages.Stage) {s t : BinPool.State m} (steps : BinPool.Steps s t) :
    classes.low ε stage t ⊆ classes.low ε stage s := by
  intro b member
  obtain ⟨⟨outside, kind⟩, level⟩ := Finset.mem_filter.mp member |>.imp_left Finset.mem_inter.mp
  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨steps.outside_witness b outside, kind⟩, level⟩

theorem Classes.low_empty_of_pool_steps {m : ℕ} (classes : Classes m) (ε : ℝ)
    (stage : FillUpStages.Stage) {s t : BinPool.State m} (steps : BinPool.Steps s t)
    (empty : classes.low ε stage s = ∅) : classes.low ε stage t = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr (by
    intro b member
    have old := classes.low_subset_of_pool_steps ε stage steps member
    rw [empty] at old
    exact Finset.notMem_empty _ old)

end BinStretching.FillUpPolicy

namespace BinStretching.RuleOne.Controller

open FillUpPolicy

def NoLowAtFour {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) : Prop :=
  s.base.table.stage = .four → classes.low ε .three s.base.physical.pool = ∅

theorem Operation.preserves_noLow_four {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {classes : Classes m} {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (before : NoLowAtFour classes s)
    (gate : (.stageFour : Action m) ∈ operation.events → classes.low ε .three s.base.physical.pool = ∅) :
    NoLowAtFour classes t := by
  have transfer := classes.low_empty_of_pool_steps ε .three operation.pool_steps
  intro four
  cases operation with
  | stageTwo => cases four
  | stageThree => cases four
  | stageFour => exact transfer (gate (List.mem_singleton_self _))
  | replan | ffPack | ffOpen | mixed | retained | hardPack | hardStart | hardAdvance | immediate | promote | finishFunding =>
    exact transfer (before four)

theorem ActionTrace.preserves_noLow_four {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {classes : Classes m} {s t : State m ε ignored} {first last : List (Fin m)}
    {items : List ℝ} {events : List (Action m)}
    (trace : ActionTrace initial capacity ignored ε s first items events t last)
    (before : NoLowAtFour classes s)
    (gate : (.stageFour : Action m) ∈ events → classes.low ε .three s.base.physical.pool = ∅) :
    NoLowAtFour classes t := by
  induction trace with
  | refl => exact before
  | next previous op physical ih =>
    apply op.preserves_noLow_four (ih (fun member => gate (List.mem_append_left _ member)))
    intro member
    exact classes.low_empty_of_pool_steps ε .three previous.pool_steps
      (gate (List.mem_append_right _ member))

end BinStretching.RuleOne.Controller

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Updated.preserves_noLow_four {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {classes : Classes m}
    {before after : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs}
    (update : Updated before after) (empty : NoLowAtFour classes before.state) :
    NoLowAtFour classes after.state :=
  update.2.2.2.preserves_noLow_four empty (by simp)

theorem AlgorithmStep.preserves_noLow_four {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest)
    (before : NoLowAtFour classes r.prepared.state) : NoLowAtFour classes t.prepared.state := by
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    apply update.preserves_noLow_four
    apply trace.preserves_noLow_four before
    intro member
    have same := List.mem_singleton.mp member
    rw [← same] at bin
    cases bin
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    apply update.preserves_noLow_four
    apply trace.preserves_noLow_four before
    intro member
    rcases eventSpec with rfl | ⟨rfl, rfl⟩
    · have same := List.mem_singleton.mp member
      have request := dispatch_low_request initial (fun _ => 18 - 2 * ε) classes r.prepared.state r.prepared.firstUse x
      rw [selected, ← same] at request
      exact request
    · simp at member
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    apply update.preserves_noLow_four
    apply trace.preserves_noLow_four before
    intro member
    rcases eventSpec with rfl | ⟨_, rfl⟩ <;> simp at member

theorem AlgorithmRun.preserves_noLow_four {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest)
    (before : NoLowAtFour classes r.prepared.state) : NoLowAtFour classes t.prepared.state := by
  induction run with
  | refl => exact before
  | step first later ih => exact ih (first.preserves_noLow_four before)

theorem Result.stageFour_low_empty {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (four : result.final.prepared.state.base.table.stage = .four) :
    classes.low ε .three result.final.prepared.state.base.physical.pool = ∅ := by
  apply result.execution.preserves_noLow_four _ four
  apply result.initialUpdate.preserves_noLow_four
  intro initialFour
  rw [result.initialBase] at initialFour
  cases initialFour

end BinStretching.FillUpPolicy
