import BinStretching.FillUpSequentialEquivalence
set_option autoImplicit false
namespace ConstructionChecks
open BinStretching BinStretching.FillUpPolicy BinStretching.RuleOne BinStretching.RuleOne.Controller

noncomputable def recursiveSequentialFinish {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    {xs : List ℝ} (r : Runtime initial credit initialΦ ε unused special classes xs) (input : List ℝ)
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) (budget : input.sum ≤ r.prepared.state.base.physical.packing.Φ)
    (normalized : ¬(r.prepared.state.base.table.stage = .one ∧ r.prepared.state.funding.available = ∅)) :
    SequentialResult r input := by
  classical
  induction input generalizing xs with
  | nil => exact ⟨xs, r, [], .refl r [], Or.inl rfl, normalized⟩
  | cons x tail ih =>
    have size := sizes x (by simp)
    have tailSizes : ∀ y ∈ tail, 0 ≤ y ∧ y ≤ 12 := fun y member => sizes y (List.mem_cons_of_mem _ member)
    have tailNonneg := List.sum_nonneg (fun y member => (tailSizes y member).1)
    have within : x ≤ r.prepared.state.base.physical.packing.Φ := by
      simp only [List.sum_cons] at budget
      linarith [size.1]
    cases advanceOne assumptions r x size.1 within size.2 with
    | stopped next run exhausted stageComplete =>
      exact ⟨xs, next, x :: tail, by simpa using run.append_suffix tail, Or.inr exhausted, stageComplete⟩
    | packed next run stageComplete =>
      have balance := run.budget_balance
      have tailBudget : tail.sum ≤ next.prepared.state.base.physical.packing.Φ := by
        simp only [List.sum_cons, List.sum_nil, add_zero, sub_zero] at balance budget
        linarith
      let later := ih next tailSizes tailBudget stageComplete
      have first : AlgorithmRun initial credit initialΦ ε unused special classes r (x :: tail) next tail :=
        by simpa using run.append_suffix tail
      exact ⟨later.consumed, later.final, later.remaining,
        first.trans later.execution, later.terminal, later.stageComplete⟩

theorem oneItem_cases_constant {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m} {xs : List ℝ}
    {r : Runtime initial credit initialΦ ε unused special classes xs} {x : ℝ}
    {β : Type} (chosen : OneItemResult r x)
    (stopped : ∀ next, AlgorithmRun initial credit initialΦ ε unused special classes r [x] next [x] →
      Exhausted classes next.prepared.state →
      ¬(next.prepared.state.base.table.stage = .one ∧ next.prepared.state.funding.available = ∅) → β)
    (packed : ∀ next, AlgorithmRun initial credit initialΦ ε unused special classes r [x] next [] →
      ¬(next.prepared.state.base.table.stage = .one ∧ next.prepared.state.funding.available = ∅) → β) :
    OneItemResult.rec (motive := fun t => chosen = t → β)
      (fun next run exhausted normalized _ => stopped next run exhausted normalized)
      (fun next run normalized _ => packed next run normalized) chosen rfl =
    OneItemResult.rec (motive := fun _ => β) stopped packed chosen := by
  cases chosen <;> rfl

theorem recursive_observation {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    {xs : List ℝ} (r : Runtime initial credit initialΦ ε unused special classes xs) (input : List ℝ)
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) (budget : input.sum ≤ r.prepared.state.base.physical.packing.Φ)
    (normalized : ¬(r.prepared.state.base.table.stage = .one ∧ r.prepared.state.funding.available = ∅)) :
    (recursiveSequentialFinish assumptions r input sizes budget normalized).observation =
      CausalFold.run (arrivalStep assumptions) ⟨xs, r⟩ input := by
  classical
  induction input generalizing xs with
  | nil => rfl
  | cons x tail ih =>
    have size := sizes x (by simp)
    have tailSizes : ∀ y ∈ tail, 0 ≤ y ∧ y ≤ 12 := fun y member => sizes y (List.mem_cons_of_mem _ member)
    have tailNonneg := List.sum_nonneg (fun y member => (tailSizes y member).1)
    have within : x ≤ r.prepared.state.base.physical.packing.Φ := by
      simp only [List.sum_cons] at budget
      linarith [size.1]
    have valid : 0 ≤ x ∧ x ≤ r.prepared.state.base.physical.packing.Φ ∧ x ≤ 12 :=
      ⟨size.1, within, size.2⟩
    unfold recursiveSequentialFinish
    dsimp only
    rw [oneItem_cases_constant]
    cases selected : advanceOne assumptions r x size.1 within size.2 with
    | stopped next run exhausted stageComplete =>
      simp only [selected, SequentialResult.observation, CausalFold.run, arrivalStep, dite_eq_left valid]
    | packed next run stageComplete =>
      have balance := run.budget_balance
      have tailBudget : tail.sum ≤ next.prepared.state.base.physical.packing.Φ := by
        simp only [List.sum_cons, List.sum_nil, add_zero, sub_zero] at balance budget
        linarith
      simpa only [recursiveSequentialFinish, selected, SequentialResult.observation, CausalFold.run, arrivalStep, dite_eq_left valid]
        using ih next tailSizes tailBudget stageComplete


theorem recursive_eq_causal : @recursiveSequentialFinish = @sequentialFinish := by
  funext m initial credit initialΦ ε unused special classes assumptions xs r input sizes budget normalized
  apply SequentialResult.observation_injective
  exact (recursive_observation assumptions r input sizes budget normalized).trans
    (sequentialFinish_observation assumptions r input sizes budget normalized).symm

#print axioms recursive_eq_causal
/-- Bin-count inequality plus twice the weight inequality, followed by coverage. -/
theorem stageThreeA_simpler_bound (e x₁ x₂ x₃ x₄ : ℝ)
    (nonneg : 0 ≤ x₃) (coverage : e ≤ x₁ + x₂ + x₃ + x₄)
    (bins : 4 / 3 * x₁ + 2 * x₂ + 2 * x₃ + 4 * x₄ + 2 * e ≤ 1 - e)
    (weight : 4 / 3 * x₁ + x₂ + 3 * x₃ + 4 * e ≤ 1) : e ≤ 1 / 5 := by
  have combined : 4 * (x₁ + x₂ + x₃ + x₄) + 4 * x₃ + 11 * e ≤ 3 := by
    linarith only [bins, weight]
  linarith only [combined, nonneg, coverage]

#print axioms stageThreeA_simpler_bound
end ConstructionChecks
