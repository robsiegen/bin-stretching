module

public import BinStretching.CausalFold
public import BinStretching.FillUpSequentialResult

/-! # The sequential fill-up result depends causally on its supplied prefix

Runtime indices are packaged with the runtime. The total arrival transition
uses only this state and the current item; invalid items stop immediately.
On certified inputs it supplies execution and accounting certificates
for the sequential fill-up interface.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

abbrev RuntimeState {m : ℕ} (initial : Fin m → ℝ) (credit : InitialCredit m)
    (initialΦ ε : ℝ) (unused special : Finset (Fin m)) (classes : Classes m) :=
  Σ xs : List ℝ, Runtime initial credit initialΦ ε unused special classes xs

noncomputable def arrivalStep {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    (state : RuntimeState initial credit initialΦ ε unused special classes) (x : ℝ) :
    Sum (RuntimeState initial credit initialΦ ε unused special classes)
      (RuntimeState initial credit initialΦ ε unused special classes) := by
  classical
  exact if valid : 0 ≤ x ∧ x ≤ state.2.prepared.state.base.physical.packing.Φ ∧ x ≤ 12 then
    match advanceOne assumptions state.2 x valid.1 valid.2.1 valid.2.2 with
    | .stopped next _ _ _ => .inl ⟨state.1, next⟩
    | .packed next _ _ => .inr ⟨x :: state.1, next⟩
  else .inl state

def SequentialResult.observation {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs input : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    (result : SequentialResult r input) :
    RuntimeState initial credit initialΦ ε unused special classes × List ℝ :=
  (⟨result.consumed, result.final⟩, result.remaining)

theorem arrivalFold_spec {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    {xs : List ℝ} (r : Runtime initial credit initialΦ ε unused special classes xs) (input : List ℝ)
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) (budget : input.sum ≤ r.prepared.state.base.physical.packing.Φ)
    (normalized : ¬(r.prepared.state.base.table.stage = .one ∧ r.prepared.state.funding.available = ∅)) :
    let result := CausalFold.run (arrivalStep assumptions) ⟨xs, r⟩ input
    AlgorithmRun initial credit initialΦ ε unused special classes r input result.1.2 result.2 ∧
      (result.2 = [] ∨ Exhausted classes result.1.2.prepared.state) ∧
      ¬(result.1.2.prepared.state.base.table.stage = .one ∧ result.1.2.prepared.state.funding.available = ∅) := by
  classical
  induction input generalizing xs with
  | nil => exact ⟨.refl r [], Or.inl rfl, normalized⟩
  | cons x tail ih =>
    have size := sizes x (by simp)
    have tailSizes : ∀ y ∈ tail, 0 ≤ y ∧ y ≤ 12 := fun y member => sizes y (List.mem_cons_of_mem _ member)
    have tailNonneg := List.sum_nonneg (fun y member => (tailSizes y member).1)
    have within : x ≤ r.prepared.state.base.physical.packing.Φ := by
      simp only [List.sum_cons] at budget
      linarith [size.1]
    have valid : 0 ≤ x ∧ x ≤ r.prepared.state.base.physical.packing.Φ ∧ x ≤ 12 :=
      ⟨size.1, within, size.2⟩
    cases selected : advanceOne assumptions r x size.1 within size.2 with
    | stopped next run exhausted stageComplete =>
      have evaluated : CausalFold.run (arrivalStep assumptions) ⟨xs, r⟩ (x :: tail) =
          (⟨xs, next⟩, x :: tail) := by
        simp only [CausalFold.run, arrivalStep, dite_eq_left valid, selected]
      rw [evaluated]
      exact ⟨by simpa only [List.singleton_append] using run.append_suffix tail,
        Or.inr exhausted, stageComplete⟩
    | packed next run stageComplete =>
      have balance := run.budget_balance
      have tailBudget : tail.sum ≤ next.prepared.state.base.physical.packing.Φ := by
        simp only [List.sum_cons, List.sum_nil, add_zero, sub_zero] at balance budget
        linarith
      have evaluated : CausalFold.run (arrivalStep assumptions) ⟨xs, r⟩ (x :: tail) =
          CausalFold.run (arrivalStep assumptions) ⟨x :: xs, next⟩ tail := by
        simp only [CausalFold.run, arrivalStep, dite_eq_left valid, selected]
      rw [evaluated]
      have later := ih next tailSizes tailBudget stageComplete
      have first : AlgorithmRun initial credit initialΦ ε unused special classes r (x :: tail) next tail :=
        by simpa only [List.singleton_append, List.nil_append] using run.append_suffix tail
      exact ⟨first.trans later.1, later.2⟩

noncomputable def arrivalFinish {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    {xs : List ℝ} (r : Runtime initial credit initialΦ ε unused special classes xs) (input : List ℝ)
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) (budget : input.sum ≤ r.prepared.state.base.physical.packing.Φ)
    (normalized : ¬(r.prepared.state.base.table.stage = .one ∧ r.prepared.state.funding.available = ∅)) :
    SequentialResult r input :=
  let result := CausalFold.run (arrivalStep assumptions) ⟨xs, r⟩ input
  let certified := arrivalFold_spec assumptions r input sizes budget normalized
  ⟨result.1.1, result.1.2, result.2, certified.1, certified.2.1, certified.2.2⟩


end BinStretching.FillUpPolicy
