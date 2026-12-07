module

public import BinStretching.FillUpHardStages
public import BinStretching.FillUpGeometry

/-! # The classifier supplies every local quota inequality -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem ItemKind.hard_properties {ε β₀ x : ℝ} (hε : Admissible ε)
    (upper : β₀ ≤ 6 - 6 * ε) {stage : FillUpStages.Stage} {item : ItemKind} {kind : HardKind}
    (range : item.range ε (beta ε β₀ stage) x stage) (selected : item.hard stage = some kind) :
    kind.lower ε (hardBeta ε β₀ kind) ≤ x ∧ hardLive stage kind ∧
    1 ≤ FillUpStages.activeQuota stage kind.tableKind ∧
    (kind.quota .special : ℝ) * x ≤ 10 + 6 * ε ∧
    (kind = .largeMinus → 2 * x ≤ 18 - 2 * ε - beta ε β₀ stage) ∧
    (kind ≠ .largeMinus → (kind.quota .outside : ℝ) * x ≤ 18 - 2 * ε) := by
  have hlo := (beta_bounds hε upper stage).1
  have hhi := (beta_bounds hε upper stage).2
  have h23 := beta_increases (β₀ := β₀) hε
  have hβ : beta ε β₀ stage ≤ betaThree ε β₀ := by cases stage <;> first | exact h23 | exact le_rfl
  cases item <;> simp only [ItemKind.hard, reduceCtorEq, Option.some.injEq] at selected
  case quarterPlus =>
    subst kind
    have lower : (18 - 2 * ε - betaThree ε β₀) / 3 ≤ x := by
      rcases (min_lt_iff.mp range.1) with first | second
      · linarith
      · exact False.elim (not_lt_of_ge range.2.1 second)
    rcases range with ⟨_, bound, stageNe⟩
    refine ⟨lower, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hardLive, dormant, retired]
    · simp [HardKind.tableKind, FillUpStages.activeQuota, stageNe]
    · change 2 * x ≤ _; linarith [hε.1]
    · intro h; cases h
    · intro _; change 4 * x ≤ _; linarith
  case largeMinus =>
    subst kind
    rcases range with ⟨lower, bound, stageNe⟩
    refine ⟨lower.le, ?_, ?_, ?_, ?_, by intro h; exact False.elim (h rfl)⟩
    · simp [hardLive, dormant, retired]
    · simp [HardKind.tableKind, FillUpStages.activeQuota, stageNe]
    · simp only [HardKind.quota, largeQuota, Nat.cast_one, one_mul]; linarith [hε.1]
    · intro _; linarith
  case largePlus =>
    rcases range with ⟨lower, bound, stageNe⟩
    cases stage
    · exact False.elim (stageNe rfl)
    all_goals simp only [reduceCtorEq, ↓reduceIte] at selected
    all_goals subst kind
    all_goals
      simp only [HardKind.lower, hardBeta, beta] at lower ⊢
      refine ⟨lower.le, ?_, by decide, ?_, ?_, ?_⟩
      · simp [hardLive, dormant, retired]
      · simp only [HardKind.quota, largeQuota, Nat.cast_one, one_mul]; linarith [hε.1]
      · intro h; cases h
      · intro _; change 2 * x ≤ _; linarith


theorem quota_capacity {m : ℕ} {ε β₀ x : ℝ} {initial : Fin m → ℝ}
    {stage : FillUpStages.Stage} {kind : HardKind} {phase : GroupSchedule.Phase} {b : Fin m}
    (specialSize : (kind.quota .special : ℝ) * x ≤ 10 + 6 * ε)
    (minusSize : kind = .largeMinus → 2 * x ≤ 18 - 2 * ε - beta ε β₀ stage)
    (otherSize : kind ≠ .largeMinus → (kind.quota .outside : ℝ) * x ≤ 18 - 2 * ε)
    (initialBound : initial b ≤ 8 - 8 * ε)
    (location : HardLocation initial ε β₀ stage kind phase b) :
    (kind.quota phase : ℝ) * x ≤ (18 - 2 * ε) - initial b := by
  cases phase with
  | special => linarith
  | outside =>
    have place := location rfl
    by_cases same : kind = .largeMinus
    · subst kind
      simp only [↓reduceIte] at place
      change 2 * x ≤ _
      linarith [minusSize rfl]
    · simp only [same, ↓reduceIte] at place
      rw [place, sub_zero]
      exact otherSize same

end BinStretching.FillUpPolicy
