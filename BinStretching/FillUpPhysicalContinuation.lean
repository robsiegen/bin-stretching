module

public import BinStretching.FillUpComplete
public import BinStretching.StartingPhysicalPrefix

/-! # Lifting the actual fill-up insertion sequence to existing physical bins -/

@[expose] public section

namespace BinStretching

theorem CreditedPacking.Run.physical_on {m n : ℕ} {capacity initialΦ : ℝ}
    {initial ignored : Fin n → ℝ} {xs : List ℝ} {state : CreditedPacking.State n}
    (run : CreditedPacking.Run initial (fun _ => capacity) ignored initialΦ xs state)
    (index : Fin n ↪ Fin m) (physical : Fin m → List ℝ)
    (upper : ∀ i, (physical (index i)).sum ≤ initial i) :
    ∃ final, Starting.PackingRun (fun _ => capacity) physical xs.reverse final ∧
      (∀ i, final (index i) = state.bins i ++ physical (index i)) ∧
      (∀ b, (∀ i, index i ≠ b) → final b = physical b) := by
  classical
  induction run with
  | empty => exact ⟨physical, .nil _, fun _ => rfl, fun _ _ => rfl⟩
  | @pack xs state previous j x nonneg within fits ih =>
    obtain ⟨before, execution, contents, untouched⟩ := ih
    have actualFits : (before (index j)).sum + x ≤ capacity := by
      rw [contents, List.sum_append]
      linarith [upper j]
    let final := Function.update before (index j) (x :: before (index j))
    refine ⟨final, ?_, ?_, ?_⟩
    · simpa only [List.reverse_cons] using execution.append (.cons (index j) x nonneg actualFits (.nil _))
    · intro i
      by_cases same : i = j
      · subst i
        simp only [final, Function.update_self, CreditedPacking.put, List.cons_append, contents]
      · have different : index i ≠ index j := fun eq => same (index.injective eq)
        simpa only [final, Function.update_of_ne different, CreditedPacking.put,
          Function.update_of_ne same] using contents i
    · intro b excluded
      have different : b ≠ index j := (excluded j).symm
      simpa only [final, Function.update_of_ne different] using untouched b excluded

theorem FillUpPolicy.Result.physical_on {m n : ℕ} {ε initialΦ : ℝ}
    {initial : Fin n → ℝ} {credit : RuleOne.Controller.InitialCredit n}
    {unused : Finset (Fin n)} {classes : FillUpPolicy.Classes n} {input : List ℝ}
    {order : RuleOne.Controller.InitialOrder unused}
    (result : FillUpPolicy.Result initial credit initialΦ ε unused classes input order)
    (index : Fin n ↪ Fin m) (physical : Fin m → List ℝ)
    (upper : ∀ i, (physical (index i)).sum ≤ initial i) :
    ∃ final, Starting.PackingRun (fun _ => 18 - 2 * ε) physical result.consumed.reverse final ∧
      (∀ i, final (index i) = result.final.prepared.state.base.physical.packing.bins i ++ physical (index i)) ∧
      (∀ b, (∀ i, index i ≠ b) → final b = physical b) := by
  have certified := (result.final.prepared.run.invariants result.assumptions.admissible).1
  exact certified.invariants.1.components.1.physical.components.1.physical_on index physical upper

end BinStretching
