module

public import BinStretching.FillUpSequentialCausality

/-! # Exact restart and stopped-prefix laws for certified single-arrival fill-up -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

section
variable {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
  {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
  (assumptions : Assumptions initial credit initialΦ ε unused special classes)
  {xs : List ℝ} (r : Runtime initial credit initialΦ ε unused special classes xs)
  (arrived suffix : List ℝ)
  (sizes : ∀ x ∈ arrived, 0 ≤ x ∧ x ≤ 12)
  (budget : arrived.sum ≤ r.prepared.state.base.physical.packing.Φ)
  (fullSizes : ∀ x ∈ arrived ++ suffix, 0 ≤ x ∧ x ≤ 12)
  (fullBudget : (arrived ++ suffix).sum ≤ r.prepared.state.base.physical.packing.Φ)
  (normalized : ¬(r.prepared.state.base.table.stage = .one ∧ r.prepared.state.funding.available = ∅))





end
end BinStretching.FillUpPolicy
