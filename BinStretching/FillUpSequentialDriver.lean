module

public import BinStretching.FillUpSequentialCausality

/-! # The sequential fill-up interface uses the canonical causal fold

The sequential result is constructed by arrivalFinish, which processes
the input through the causal fold and supplies the physical execution
and accounting certificates.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

noncomputable def sequentialFinish {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    {xs : List ℝ} (r : Runtime initial credit initialΦ ε unused special classes xs) (input : List ℝ)
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) (budget : input.sum ≤ r.prepared.state.base.physical.packing.Φ)
    (normalized : ¬(r.prepared.state.base.table.stage = .one ∧ r.prepared.state.funding.available = ∅)) :
    SequentialResult r input :=
  arrivalFinish assumptions r input sizes budget normalized

end BinStretching.FillUpPolicy
