module

public import BinStretching.FillUpSequentialDriver

/-! # Public fill-up construction using initialization and single-arrival choices

Initialization uses the finite-input driver only on the fixed empty list.
Subsequent choices use advanceOne at the current item. The result satisfies the
Result interface, so its physical and accounting certificates are reusable.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Result.empty_input_remaining {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes [] initialOrder) : result.remaining = [] := by
  have split := result.input_conserved
  exact (List.append_eq_nil_iff.mp split.symm).2

theorem Result.empty_input_budget {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes [] initialOrder) :
    result.final.prepared.state.base.physical.packing.Φ = initialΦ := by
  have balance := result.execution.budget_balance
  rw [result.empty_input_remaining] at balance
  simp only [List.sum_nil, sub_zero] at balance
  rw [result.initialUpdate.1, result.initialBase] at balance
  exact balance.symm

noncomputable def sequentialFillUp {m : ℕ} (initial : Fin m → ℝ) (credit : InitialCredit m) (initialΦ ε : ℝ)
    (unused : Finset (Fin m)) (classes : Classes m) (input : List ℝ)
    (hε : Admissible ε) (geometry : Geometry ε initial credit.first unused classes)
    (capacity : ∀ b, initial b ≤ 18 - 2 * ε) (emptyInitial : classes.empty ⊆ unused)
    (hΦ : 0 ≤ initialΦ)
    (budget : initialΦ + ∑ b, credit.ignored b ≤ ((unused.card : ℝ) - 100 + 4) * (9 - ε))
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) (volume : input.sum ≤ initialΦ)
    (initialOrder : InitialOrder unused := InitialOrder.fixed unused) :
    Result initial credit initialΦ ε unused classes input initialOrder := by
  let base := fillUp initial credit initialΦ ε unused classes [] hε geometry capacity emptyInitial hΦ budget
    (by simp) (by simpa using hΦ) initialOrder
  let result := sequentialFinish base.assumptions base.final input sizes
    (by rw [base.empty_input_budget]; exact volume) base.stageComplete
  have initialRun : AlgorithmRun initial credit initialΦ ε unused base.special classes
      base.start input base.final input := by
    simpa only [List.nil_append, base.empty_input_remaining] using base.execution.append_suffix input
  exact {
    special := base.special
    assumptions := base.assumptions
    before := base.before
    start := base.start
    consumed := result.consumed
    final := result.final
    remaining := result.remaining
    initialBase := base.initialBase
    initialMethods := base.initialMethods
    initialFirstUse := base.initialFirstUse
    initialUpdate := base.initialUpdate
    execution := initialRun.trans result.execution
    terminal := result.terminal
    stageComplete := result.stageComplete }

end BinStretching.FillUpPolicy
