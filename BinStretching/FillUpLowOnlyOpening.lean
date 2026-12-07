module

public import BinStretching.FillUpEarlyOpening

/-! # Quarter-minus and large-minus groups avoid empty bins before Stage 4 in either beta branch -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

def LowEmptyFamily : Family → Prop
  | .inl .quarterMinus | .inr (.inl .largeMinus) => True
  | _ => False

theorem lowEmptyFamily_early (kind : Family) (selected : LowEmptyFamily kind) : EarlyEmptyFamily kind := by
  rcases kind with k | (k | k)
  · cases k <;> simp_all [LowEmptyFamily, EarlyEmptyFamily]
  · cases k <;> simp_all [LowEmptyFamily, EarlyEmptyFamily]
  · exact False.elim selected

theorem Action.openingAvoids_mono {m : ℕ} (action : Action m) (small large : Family → Prop)
    (bins : Finset (Fin m)) (inclusion : ∀ kind, small kind → large kind)
    (before : action.openingAvoids large bins) : action.openingAvoids small bins := by
  cases action <;> simp only [Action.openingAvoids] at before ⊢
  all_goals exact fun selected => before (inclusion _ selected)

theorem ownDispatch_avoids_low_early {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (barrier : Fin m) (s : State m ε ignored)
    (kind : ItemKind) (x : ℝ)
    (ordered : BinPool.Ordered s.base.physical.pool) (witness : barrier ∈ outside s.base.physical.pool)
    (beyond : ∀ b ∈ classes.empty, barrier < b) (separate : Disjoint classes.lowKinds classes.empty)
    (early : s.base.table.stage ≠ .four) :
    (ownDispatch initial capacity classes s kind x).openingAvoids LowEmptyFamily classes.empty := by
  by_cases quarter : kind = .quarterPlus
  · subst kind
    exact hardDispatch_avoids_unprotected _ _ _ _ _ (by simp [LowEmptyFamily])
  · exact Action.openingAvoids_mono _ _ _ _ lowEmptyFamily_early
      (ownDispatch_avoids_early initial capacity classes barrier s kind x quarter ordered witness beyond separate early)

theorem dispatch_avoids_low_early {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (barrier : Fin m) (s : State m ε ignored)
    (firstUse : List (Fin m)) (x : ℝ)
    (ordered : BinPool.Ordered s.base.physical.pool) (witness : barrier ∈ outside s.base.physical.pool)
    (beyond : ∀ b ∈ classes.empty, barrier < b) (separate : Disjoint classes.lowKinds classes.empty)
    (early : s.base.table.stage ≠ .four) :
    (dispatch initial capacity classes s firstUse x).openingAvoids LowEmptyFamily classes.empty := by
  simp only [dispatch]
  split_ifs
  · trivial
  · split
    · trivial
    · exact ownDispatch_avoids_low_early _ _ _ _ _ _ _ ordered witness beyond separate early
  · exact ownDispatch_avoids_low_early _ _ _ _ _ _ _ ordered witness beyond separate early

end BinStretching.FillUpPolicy
