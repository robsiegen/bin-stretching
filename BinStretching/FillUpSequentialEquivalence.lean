module

public import BinStretching.FillUpCausalComplete

/-! # Exact agreement of the sequential and total causal fill-up drivers

Both public names use the same causal fold. Their equality and runtime
observation equations therefore follow by unfolding the definitions. The
restart law is available through the sequential interface.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy
open RuleOne RuleOne.Controller

theorem sequentialFinish_observation {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    {xs : List ℝ} (r : Runtime initial credit initialΦ ε unused special classes xs) (input : List ℝ)
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) (budget : input.sum ≤ r.prepared.state.base.physical.packing.Φ)
    (normalized : ¬(r.prepared.state.base.table.stage = .one ∧ r.prepared.state.funding.available = ∅)) :
    (sequentialFinish assumptions r input sizes budget normalized).observation =
      CausalFold.run (arrivalStep assumptions) ⟨xs, r⟩ input := rfl

theorem SequentialResult.observation_injective {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs input : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs} :
    Function.Injective (SequentialResult.observation (r := r) (input := input)) := by
  intro first second same
  cases first with
  | mk consumed final remaining execution terminal stageComplete =>
    cases second with
    | mk consumed' final' remaining' execution' terminal' stageComplete' =>
      simp only [SequentialResult.observation, Prod.mk.injEq, Sigma.mk.inj_iff] at same
      obtain ⟨⟨rfl, sameFinal⟩, rfl⟩ := same
      cases eq_of_heq sameFinal
      rfl




end BinStretching.FillUpPolicy
