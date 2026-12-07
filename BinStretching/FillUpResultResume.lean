module

public import BinStretching.FillUpRuntimePhysical
public import BinStretching.FillUpSequentialComplete

/-! # Resuming a certified fill-up result after its supplied prefix ends -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

section
variable {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
  {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
  {initialOrder : InitialOrder unused}

def Result.resume (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (finished : result.remaining = []) {suffix : List ℝ} (later : SequentialResult result.final suffix) :
    Result initial credit initialΦ ε unused classes (input ++ suffix) initialOrder where
  special := result.special
  assumptions := result.assumptions
  before := result.before
  start := result.start
  consumed := later.consumed
  final := later.final
  remaining := later.remaining
  initialBase := result.initialBase
  initialMethods := result.initialMethods
  initialFirstUse := result.initialFirstUse
  initialUpdate := result.initialUpdate
  execution := by
    have first : AlgorithmRun initial credit initialΦ ε unused result.special classes
        result.start (input ++ suffix) result.final suffix := by
      simpa only [finished, List.nil_append] using result.execution.append_suffix suffix
    exact first.trans later.execution
  terminal := later.terminal
  stageComplete := later.stageComplete

theorem Result.finished_budget (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (finished : result.remaining = []) : result.final.prepared.state.base.physical.packing.Φ = initialΦ - input.sum := by
  have balance := result.execution.budget_balance
  rw [finished, result.initialUpdate.1, result.initialBase] at balance
  change initialΦ - input.sum = result.final.prepared.state.base.physical.packing.Φ - [].sum at balance
  simpa only [List.sum_nil, sub_zero] using balance.symm

theorem Result.finished_input (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (finished : result.remaining = []) : input = result.consumed.reverse := by
  simpa only [finished, List.append_nil] using result.input_conserved

end
end BinStretching.FillUpPolicy
