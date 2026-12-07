module

public import BinStretching.FillUpSpecialFamilyCoverage

/-! # An immediate item beyond a surviving outside bin is strictly a top item -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

def ImmediateFamily : Family → Prop
  | .inr (.inr _) => True
  | _ => False

theorem ownDispatch_avoids_immediate_beyond {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (barrier : Fin m) (s : State m ε ignored)
    (kind : ItemKind) (x : ℝ) (notTop : kind ≠ .top) (bins : Finset (Fin m))
    (ordered : BinPool.Ordered s.base.physical.pool) (witness : barrier ∈ outside s.base.physical.pool)
    (beyond : ∀ b ∈ bins, barrier < b) :
    (ownDispatch initial capacity classes s kind x).openingAvoids ImmediateFamily bins := by
  cases kind
  case top => contradiction
  all_goals simp only [ownDispatch, ItemKind.ff, ItemKind.hard]
  case quarterPlus => exact hardDispatch_avoids_unprotected _ _ _ _ _ (by simp [ImmediateFamily])
  case largeMinus => exact hardDispatch_avoids_unprotected _ _ _ _ _ (by simp [ImmediateFamily])
  case largePlus => split_ifs <;> exact hardDispatch_avoids_unprotected _ _ _ _ _ (by simp [ImmediateFamily])
  case large => split_ifs; trivial; exact chooseSpecial_avoids_all _ _ _ _ (by intro b; simp [Action.openingAvoids, ImmediateFamily])
  case big => exact chooseSpecial_avoids_beyond _ _ _ _ _ ordered witness beyond (by intro b clear _; exact clear)
  all_goals split
  all_goals first | trivial | exact openFF_avoids_unprotected _ _ _ _ _ (by simp [ImmediateFamily])

theorem classify_top_strict {ε β x : ℝ} {stage : FillUpStages.Stage}
    (top : classify ε β stage x = .top) : 10 + 6 * ε < x := by
  unfold classify at top
  split_ifs at top; simp_all

theorem dispatch_immediate_top_beyond {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (barrier : Fin m) (s : State m ε ignored)
    (firstUse : List (Fin m)) (x : ℝ) (ordered : BinPool.Ordered s.base.physical.pool)
    (witness : barrier ∈ outside s.base.physical.pool) (b : Fin m)
    (chosen : dispatch initial capacity classes s firstUse x = .immediate b) (beyond : barrier < b) :
    10 + 6 * ε < x := by
  by_cases top : classify ε (beta ε classes.betaInitial s.base.table.stage) s.base.table.stage x = .top
  · exact classify_top_strict top
  have avoided := ownDispatch_avoids_immediate_beyond initial capacity classes barrier s _ x top
    (Finset.univ.filter (barrier < ·)) ordered witness (by intro c member; exact (Finset.mem_filter.mp member).2)
  have gate : (dispatch initial capacity classes s firstUse x).openingAvoids ImmediateFamily
      (Finset.univ.filter (barrier < ·)) := by
    simp only [dispatch]
    split_ifs
    · trivial
    · split
      · trivial
      · exact avoided
    · exact avoided
  rw [chosen] at gate
  exact False.elim (gate trivial (Finset.mem_filter.mpr ⟨Finset.mem_univ _, beyond⟩))

end BinStretching.FillUpPolicy
