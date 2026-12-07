module

public import BinStretching.FillUpProfileInvariant

/-! # Constructing the next profile from the chosen bin and current item -/

@[expose] public section

namespace BinStretching.RuleOne

noncomputable def FFKind.itemUpper (ε β : ℝ) : FFKind → ℝ
  | .firstSmall => (10 + 6 * ε) / 3
  | .secondSmall => 5 + 3 * ε
  | .easy => 6 + 2 * ε
  | .quarter => (9 - ε) / 2
  | .quarterMinus => FillUpPolicy.quarterUpper ε β
  | .large => 9 - ε

structure FFSelection {ε : ℝ} {kind : FFKind} (a : FFMethod ε kind) (β level credit x : ℝ) : Prop where
  notLarge : kind ≠ .large
  betaBound : β ≤ 6 - 6 * ε
  levelBound : level ≤ 8 - 8 * ε
  creditBound : level - credit ≤ 6 - 6 * ε
  creditNonneg : 0 ≤ credit
  easyBound : kind = .easy → level ≤ 6 - 6 * ε
  fourthBound : kind = .quarterMinus → a.state.opened % 4 = 3 → level ≤ β
  ordered : kind = .firstSmall ∨ kind = .quarter →
    ∀ i, i.val < a.state.opened → min (a.capacity i) (12 + 4 * ε) ≤
      min (18 - 2 * ε - level) (12 + 4 * ε)
  inherited : kind = .quarterMinus → ∀ i, FillUpPolicy.quarterUpper ε β ≤ a.upper i
  size : x ≤ kind.itemUpper ε β

theorem FFSelection.plan {ε : ℝ} {kind : FFKind} {a : FFMethod ε kind} {β level credit x : ℝ}
    (selection : FFSelection a β level credit x) (hε : Admissible ε) :
    ∃ p : a.Replan,
      (∀ j, j.val = a.state.opened → p.capacity j = 18 - 2 * ε - level) ∧
      (∀ j, j.val = a.state.opened → p.released j = credit) ∧
      (∀ i, x ≤ p.upper i) ∧
      (kind = .quarterMinus → ∀ i, FillUpPolicy.quarterUpper ε β ≤ p.upper i) := by
  cases kind with
  | firstSmall =>
    let p := a.replanFirstSmall hε level credit selection.levelBound selection.creditBound
      selection.creditNonneg (selection.ordered (Or.inl rfl))
    refine ⟨p, nextProfile_next _ _ _ _, nextProfile_next _ _ _ _, ?_, by intro h; cases h⟩
    intro i
    change x ≤ a.upper i
    rw [a.conditions.1]
    exact selection.size
  | quarter =>
    let p := a.replanQuarter hε level credit selection.levelBound selection.creditBound
      selection.creditNonneg (selection.ordered (Or.inr rfl))
    refine ⟨p, nextProfile_next _ _ _ _, nextProfile_next _ _ _ _, ?_, by intro h; cases h⟩
    intro i
    change x ≤ a.upper i
    rw [a.conditions.1]
    exact selection.size
  | secondSmall =>
    let p := a.replanSecondSmall hε level credit selection.levelBound selection.creditNonneg
    refine ⟨p, nextProfile_next _ _ _ _, nextProfile_next _ _ _ _, ?_, by intro h; cases h⟩
    intro i
    change x ≤ a.upper i
    rw [a.conditions.1]
    exact selection.size
  | easy =>
    let p := a.replanEasy hε level credit (selection.easyBound rfl) selection.creditNonneg
    refine ⟨p, nextProfile_next _ _ _ _, nextProfile_next _ _ _ _, ?_, by intro h; cases h⟩
    intro i
    change x ≤ a.upper i
    rw [a.conditions.1]
    exact selection.size
  | quarterMinus =>
    let p := a.replanQuarterMinus hε level credit β selection.betaBound selection.levelBound
      selection.creditNonneg (fun _ => selection.creditBound) (selection.fourthBound rfl)
    have inherited : ∀ i, FillUpPolicy.quarterUpper ε β ≤ p.upper i := by
      apply nextProfile_lower
      · exact fun i _ => selection.inherited rfl i
      · exact le_rfl
      · exact le_rfl
    exact ⟨p, nextProfile_next _ _ _ _, nextProfile_next _ _ _ _,
      fun i => selection.size.trans (inherited i), fun _ => inherited⟩
  | large => exact False.elim (selection.notLarge rfl)

end BinStretching.RuleOne
