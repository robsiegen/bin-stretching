module

public import BinStretching.FillUpEarlyOpening
public import BinStretching.FillUpBoundedStageOwnership

/-! # The classifier excludes late families before their stage begins -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

def GroupedFamily : Family → Prop
  | .inl .quarterMinus | .inr (.inl _) => True
  | _ => False

def LatePlusFamily : Family → Prop
  | .inr (.inl .largePlusAfter) => True
  | _ => False

theorem openFF_avoids_unprotected {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (families : Family → Prop) (bins : Finset (Fin m)) (classes : Classes m)
    (s : State m ε ignored) (kind : FFKind) (notSelected : ¬families (.inl kind)) :
    (openFF classes s kind).openingAvoids families bins := by
  cases kind
  case easy => simp only [openFF]; split <;> first | exact fun selected => False.elim (notSelected selected) | trivial
  case quarterMinus =>
    simp only [openFF]
    split_ifs
    · exact chooseOutside_avoids_all _ _ _ _ _ _ _ _ (by intro b selected; exact False.elim (notSelected selected))
    · exact chooseSpecial_avoids_all _ _ _ _ (by intro b selected; exact False.elim (notSelected selected))
  all_goals exact chooseSpecial_avoids_all _ _ _ _ (by intro b selected; exact False.elim (notSelected selected))



theorem ownDispatch_avoids_latePlus {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (kind : ItemKind) (x : ℝ) (bins : Finset (Fin m))
    (early : s.base.table.stage = .two ∨ kind ≠ .largePlus) :
    (ownDispatch initial capacity classes s kind x).openingAvoids LatePlusFamily bins := by
  cases kind
  all_goals simp only [ownDispatch, ItemKind.ff, ItemKind.hard]
  case quarterPlus => exact hardDispatch_avoids_unprotected _ _ _ _ _ (by simp [LatePlusFamily])
  case largeMinus => exact hardDispatch_avoids_unprotected _ _ _ _ _ (by simp [LatePlusFamily])
  case largePlus =>
    have two : s.base.table.stage = .two := early.resolve_right (by simp)
    simp only [two, ite_true]
    exact hardDispatch_avoids_unprotected _ _ _ _ _ (by simp [LatePlusFamily])
  case large => split_ifs; trivial; exact chooseSpecial_avoids_all _ _ _ _ (by intro b; simp [Action.openingAvoids, LatePlusFamily])
  case big => exact chooseSpecial_avoids_all _ _ _ _ (by intro b; simp [Action.openingAvoids, LatePlusFamily])
  case top => split <;> simp [Action.openingAvoids, LatePlusFamily]
  all_goals split
  all_goals first | trivial | exact openFF_avoids_unprotected _ _ _ _ _ (by simp [LatePlusFamily])

theorem dispatch_beforeThree_avoids_latePlus {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (firstUse : List (Fin m)) (x : ℝ) (bins : Finset (Fin m)) (early : stageRank s.base.table.stage ≤ 1) :
    (dispatch initial capacity classes s firstUse x).openingAvoids LatePlusFamily bins := by
  have condition : s.base.table.stage = .two ∨
      classify ε (beta ε classes.betaInitial s.base.table.stage) s.base.table.stage x ≠ .largePlus := by
    cases stage : s.base.table.stage <;> simp only [stage, stageRank] at early
    · right; simp only [classify, ite_true]; split_ifs <;> decide
    · exact Or.inl rfl
    all_goals omega
  have gate := ownDispatch_avoids_latePlus initial capacity classes s _ x bins condition
  simp only [dispatch]
  split_ifs
  · trivial
  · split
    · trivial
    · exact gate
  · exact gate

theorem dispatch_beforeThree_avoids_early {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (barrier : Fin m) (s : State m ε ignored)
    (firstUse : List (Fin m)) (x : ℝ) (hε : Admissible ε)
    (ordered : BinPool.Ordered s.base.physical.pool) (witness : barrier ∈ outside s.base.physical.pool)
    (beyond : ∀ b ∈ classes.empty, barrier < b) (separate : Disjoint classes.lowKinds classes.empty)
    (early : stageRank s.base.table.stage ≤ 1) :
    (dispatch initial capacity classes s firstUse x).openingAvoids EarlyEmptyFamily classes.empty := by
  have betaBound : beta ε classes.betaInitial s.base.table.stage ≤ (9 - ε) / 2 := by
    cases stage : s.base.table.stage <;> simp only [stage, stageRank] at early
    · exact (betaTwo_bounds hε).2
    · exact (betaTwo_bounds hε).2
    all_goals omega
  have notFour : s.base.table.stage ≠ .four := by intro four; simp [four, stageRank] at early
  have gate := ownDispatch_avoids_early initial capacity classes barrier s
    (classify ε (beta ε classes.betaInitial s.base.table.stage) s.base.table.stage x) x
    (no_quarterPlus hε betaBound) ordered witness beyond separate notFour
  simp only [dispatch]
  split_ifs
  · trivial
  · split
    · trivial
    · exact gate
  · exact gate

end BinStretching.FillUpPolicy
