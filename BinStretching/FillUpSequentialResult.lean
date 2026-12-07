module

public import BinStretching.FillUpOneItem

/-! # The common result and accounting interface for sequential fill-up

A result records the actual consumed items, remaining input and certified
runtime. Both public driver names use this single interface and causal fold.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem AlgorithmStep.budget_balance {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest) :
    r.prepared.state.base.physical.packing.Φ - input.sum =
      t.prepared.state.base.physical.packing.Φ - rest.sum := by
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    rw [update.1, insertion]
    simp only [CreditedPacking.put, List.sum_cons]
    ring
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    rw [update.1, packing]
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    rw [update.1, packing]

theorem AlgorithmRun.budget_balance {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest) :
    r.prepared.state.base.physical.packing.Φ - input.sum =
      t.prepared.state.base.physical.packing.Φ - rest.sum := by
  induction run with
  | refl => rfl
  | step first later ih => exact first.budget_balance.trans ih

structure SequentialResult {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m} {xs : List ℝ}
    (r : Runtime initial credit initialΦ ε unused special classes xs) (input : List ℝ) where
  consumed : List ℝ
  final : Runtime initial credit initialΦ ε unused special classes consumed
  remaining : List ℝ
  execution : AlgorithmRun initial credit initialΦ ε unused special classes r input final remaining
  terminal : remaining = [] ∨ Exhausted classes final.prepared.state
  stageComplete : ¬(final.prepared.state.base.table.stage = .one ∧ final.prepared.state.funding.available = ∅)

end BinStretching.FillUpPolicy
