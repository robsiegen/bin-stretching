module

public import BinStretching.FillUpComplete

/-! # Appending unseen items preserves every already-certified fill-up operation

These are causality lemmas for the execution relation. They do not assert
that independent whole-input uses of Classical.choice select equal runs.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem AlgorithmStep.append_suffix {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest) (suffix : List ℝ) :
    AlgorithmStep initial credit initialΦ ε unused special classes r (input ++ suffix) t (rest ++ suffix) := by
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    exact .pack r x _ available action b selected bin packed insertion trace next update
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    exact .stage r x _ available action selected notPacking events eventSpec changed packing later trace next update
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    exact .finishStageOne r _ stage noSources events eventSpec changed packing later trace next update

theorem AlgorithmRun.append_suffix {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest) (suffix : List ℝ) :
    AlgorithmRun initial credit initialΦ ε unused special classes r (input ++ suffix) t (rest ++ suffix) := by
  induction run with
  | refl => exact .refl _ _
  | step first later ih => exact .step (first.append_suffix suffix) ih

def Result.extendExhausted {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder) (suffix : List ℝ)
    (exhausted : Exhausted classes result.final.prepared.state) :
    Result initial credit initialΦ ε unused classes (input ++ suffix) initialOrder where
  special := result.special
  assumptions := result.assumptions
  before := result.before
  start := result.start
  consumed := result.consumed
  final := result.final
  remaining := result.remaining ++ suffix
  initialBase := result.initialBase
  initialMethods := result.initialMethods
  initialFirstUse := result.initialFirstUse
  initialUpdate := result.initialUpdate
  execution := result.execution.append_suffix suffix
  terminal := Or.inr exhausted
  stageComplete := result.stageComplete


end BinStretching.FillUpPolicy
