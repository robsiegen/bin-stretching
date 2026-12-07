module

public import BinStretching.FillUpArrivalAppend
public import BinStretching.FillUpSequentialComplete

/-! # Public fill-up driver with a total causal fold and certified restart laws

Initialization is chosen once from the fixed empty input. Each subsequent
transition sees only the current runtime and item. The result retains the
Result specification for physical and exhaustion reasoning.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

noncomputable def causalFillUp {m : ℕ} (initial : Fin m → ℝ) (credit : InitialCredit m) (initialΦ ε : ℝ)
    (unused : Finset (Fin m)) (classes : Classes m) (input : List ℝ)
    (hε : Admissible ε) (geometry : Geometry ε initial credit.first unused classes)
    (capacity : ∀ b, initial b ≤ 18 - 2 * ε) (emptyInitial : classes.empty ⊆ unused)
    (hΦ : 0 ≤ initialΦ)
    (budget : initialΦ + ∑ b, credit.ignored b ≤ ((unused.card : ℝ) - 100 + 4) * (9 - ε))
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) (volume : input.sum ≤ initialΦ)
    (initialOrder : InitialOrder unused := InitialOrder.fixed unused) :
    Result initial credit initialΦ ε unused classes input initialOrder :=
  sequentialFillUp initial credit initialΦ ε unused classes input hε geometry capacity emptyInitial hΦ budget
    sizes volume initialOrder

end BinStretching.FillUpPolicy
