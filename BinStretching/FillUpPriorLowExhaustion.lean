module

public import BinStretching.FillUpLowExhaustion

/-! # The initial marked-low exhaustion certificate persists after Stage 2 -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open FillUpPolicy

def NoLowAfterThree {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) : Prop :=
  (s.base.table.stage = .three ∨ s.base.table.stage = .four) → classes.low ε .two s.base.physical.pool = ∅

theorem Operation.preserves_noLow_three {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {classes : Classes m} {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (before : NoLowAfterThree classes s)
    (gate : (.stageThree : Action m) ∈ operation.events → classes.low ε .two s.base.physical.pool = ∅) :
    NoLowAfterThree classes t := by
  have transfer := classes.low_empty_of_pool_steps ε .two operation.pool_steps
  intro later
  cases operation with
  | stageTwo => rcases later with impossible | impossible <;> cases impossible
  | stageThree => exact transfer (gate (List.mem_singleton_self _))
  | stageFour stage => exact transfer (before (Or.inl stage))
  | replan | ffPack | ffOpen | mixed | retained | hardPack | hardStart | hardAdvance | immediate | promote | finishFunding =>
    exact transfer (before later)

theorem ActionTrace.preserves_noLow_three {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {classes : Classes m} {s t : State m ε ignored} {first last : List (Fin m)}
    {items : List ℝ} {events : List (Action m)}
    (trace : ActionTrace initial capacity ignored ε s first items events t last)
    (before : NoLowAfterThree classes s)
    (gate : (.stageThree : Action m) ∈ events → classes.low ε .two s.base.physical.pool = ∅) :
    NoLowAfterThree classes t := by
  induction trace with
  | refl => exact before
  | next previous op physical ih =>
    apply op.preserves_noLow_three (ih (fun member => gate (List.mem_append_left _ member)))
    intro member
    exact classes.low_empty_of_pool_steps ε .two previous.pool_steps
      (gate (List.mem_append_right _ member))

end BinStretching.RuleOne.Controller

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Updated.preserves_noLow_three {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {classes : Classes m}
    {before after : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs}
    (update : Updated before after) (empty : NoLowAfterThree classes before.state) :
    NoLowAfterThree classes after.state :=
  update.2.2.2.preserves_noLow_three empty (by simp)

theorem AlgorithmStep.preserves_noLow_three {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest)
    (before : NoLowAfterThree classes r.prepared.state) : NoLowAfterThree classes t.prepared.state := by
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    apply update.preserves_noLow_three
    apply trace.preserves_noLow_three before
    intro member
    have same := List.mem_singleton.mp member
    rw [← same] at bin
    cases bin
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    apply update.preserves_noLow_three
    apply trace.preserves_noLow_three before
    intro member
    rcases eventSpec with rfl | ⟨rfl, rfl⟩
    · have same := List.mem_singleton.mp member
      have request := dispatch_low_request initial (fun _ => 18 - 2 * ε) classes r.prepared.state r.prepared.firstUse x
      rw [selected, ← same] at request
      exact request
    · simp at member
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    apply update.preserves_noLow_three
    apply trace.preserves_noLow_three before
    intro member
    rcases eventSpec with rfl | ⟨_, rfl⟩ <;> simp at member

theorem AlgorithmRun.preserves_noLow_three {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest)
    (before : NoLowAfterThree classes r.prepared.state) : NoLowAfterThree classes t.prepared.state := by
  induction run with
  | refl => exact before
  | step first later ih => exact ih (first.preserves_noLow_three before)

theorem Result.stageThree_low_empty {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (three : result.final.prepared.state.base.table.stage = .three) :
    classes.low ε .two result.final.prepared.state.base.physical.pool = ∅ := by
  apply result.execution.preserves_noLow_three _ (Or.inl three)
  apply result.initialUpdate.preserves_noLow_three
  intro initialLater
  rw [result.initialBase] at initialLater
  rcases initialLater with impossible | impossible <;> cases impossible

end BinStretching.FillUpPolicy
