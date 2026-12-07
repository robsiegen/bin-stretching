module

public import BinStretching.FillUpInitialMethods
public import BinStretching.FillUpSelectionOrder

/-! # Profile invariants across actual insertions and stage changes -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

def Parameters {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (β₀ : ℝ) (s : State m ε ignored) : Prop :=
  (∀ kind, (s.layout.methods.ff kind).n = m) ∧
  (∀ i, (s.layout.methods.ff .large).capacity i = 9 - ε) ∧
  (∀ i, (s.layout.methods.ff .large).released i = 0) ∧
  ∀ i, FillUpPolicy.quarterUpper ε (FillUpPolicy.beta ε β₀ s.base.table.stage) ≤
    (s.layout.methods.ff .quarterMinus).upper i

def Operation.ProfileChoices {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (β₀ : ℝ) {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t) : Prop :=
  match operation with
  | .replan _ kind plan => kind ≠ .large ∧ (kind = .quarterMinus →
      ∀ i, FillUpPolicy.quarterUpper ε (FillUpPolicy.beta ε β₀ s.base.table.stage) ≤ plan.upper i)
  | _ => True

theorem Operation.preserves_parameters {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (β₀ : ℝ) {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t) (hε : Admissible ε)
    (before : Parameters β₀ s) (choice : operation.ProfileChoices β₀) : Parameters β₀ t := by
  rcases before with ⟨planned, largeCapacity, largeCredit, quarter⟩
  cases operation with
  | replan kind plan =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; cases kind <;> cases k <;> exact planned _
    · cases kind <;> first | exact largeCapacity | exact False.elim (choice.1 rfl)
    · cases kind <;> first | exact largeCredit | exact False.elim (choice.1 rfl)
    · cases kind <;> first | exact quarter | exact choice.2 rfl
  | ffPack a =>
    rename_i kind
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; cases kind <;> cases k <;> exact planned _
    · cases kind <;> exact largeCapacity
    · cases kind <;> exact largeCredit
    · cases kind <;> exact quarter
  | ffOpen a role pool batch =>
    rename_i kind
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; cases kind <;> cases k <;> exact planned _
    · cases kind <;> exact largeCapacity
    · cases kind <;> exact largeCredit
    · cases kind <;> exact quarter
  | mixed a =>
    rename_i kind
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; cases kind <;> cases k <;> exact planned _
    · cases kind <;> exact largeCapacity
    · cases kind <;> exact largeCredit
    · cases kind <;> exact quarter
  | stageThree stage pool batch =>
    refine ⟨planned, largeCapacity, largeCredit, ?_⟩
    intro i
    have old := quarter i
    change FillUpPolicy.quarterUpper ε (FillUpPolicy.betaThree ε β₀) ≤ _
    rw [stage] at old
    exact (FillUpPolicy.quarterUpper_antitone ε (FillUpPolicy.beta_increases hε)).trans old
  | stageTwo stage pool batch =>
    refine ⟨planned, largeCapacity, largeCredit, ?_⟩
    intro i
    have old := quarter i
    rw [stage] at old
    exact old
  | stageFour stage =>
    refine ⟨planned, largeCapacity, largeCredit, ?_⟩
    intro i
    have old := quarter i
    rw [stage] at old
    exact old
  | retained | hardPack | hardStart | hardAdvance | immediate | promote | finishFunding =>
    exact ⟨planned, largeCapacity, largeCredit, quarter⟩

end BinStretching.RuleOne.Controller
