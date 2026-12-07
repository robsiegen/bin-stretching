module

public import BinStretching.FillUpDispatch

/-! # The Stage-1 dispatcher can leave at most two unused sources -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

theorem dispatch_stageOne_funding {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (firstUse : List (Fin m)) (x : ℝ) (one : s.base.table.stage = .one)
    (selected : dispatch initial capacity classes s firstUse x = .stageTwo) :
    s.funding.available.card ≤ 2 := by
  by_contra noBound
  have noShort : ¬s.funding.available.card < 3 := by omega
  have nonempty : s.funding.available ≠ ∅ := by
    intro empty
    rw [empty] at noBound
    simp at noBound
  simp only [dispatch, one, true_and, nonempty, ↓reduceIte] at selected
  unfold classify at selected
  split_ifs at selected
  all_goals simp only [↓reduceIte, ownDispatch, ItemKind.ff, ItemKind.hard, noShort, openFF, chooseSpecial] at selected
  all_goals repeat' (split at selected)
  all_goals contradiction

end BinStretching.FillUpPolicy
