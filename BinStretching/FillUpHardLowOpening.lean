module

public import BinStretching.FillUpOpeningBarrier

/-! # Only large-minus hard groups may open nonempty bins after the witness -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

def Action.hardLowOpening {m : ℕ} (classes : Classes m) (barrier : Fin m) : Action m → Prop
  | .hardStart kind b | .hardAdvance kind _ b => kind = .largeMinus ∨ b ≤ barrier ∨ b ∈ classes.empty
  | _ => True

theorem chooseSpecial_hard_low {m : ℕ} (classes : Classes m) (barrier : Fin m)
    (pool : BinPool.State m) (accept : Fin m → Action m)
    (ordered : BinPool.Ordered pool) (witness : barrier ∈ outside pool)
    (accepts : ∀ b, b ≤ barrier → (accept b).hardLowOpening classes barrier) :
    (chooseSpecial pool accept).hardLowOpening classes barrier := by
  unfold chooseSpecial
  split
  · rename_i b chosen
    exact accepts b (special_before_outside pool ordered barrier witness b ((first_spec _ _).mp chosen).1).le
  · trivial

theorem chooseEmpty_hard_low {m : ℕ} (classes : Classes m) (barrier : Fin m) (ε : ℝ)
    (stage : FillUpStages.Stage) (pool : BinPool.State m) (accept : Fin m → Action m)
    (accepts : ∀ b ∈ classes.empty, (accept b).hardLowOpening classes barrier) :
    (chooseOutside classes ε stage pool false accept).hardLowOpening classes barrier := by
  simp only [chooseOutside, Bool.false_eq_true, false_and, ↓reduceIte]
  split
  · rename_i b chosen
    exact accepts b (Finset.mem_inter.mp ((first_spec _ _).mp chosen).1).2
  · trivial

theorem hardDispatch_hard_low {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (barrier : Fin m) (s : State m ε ignored) (kind : HardKind)
    (ordered : BinPool.Ordered s.base.physical.pool)
    (witness : barrier ∈ outside s.base.physical.pool) :
    (hardDispatch classes s kind).hardLowOpening classes barrier := by
  unfold hardDispatch
  split
  · exact chooseSpecial_hard_low _ _ _ _ ordered witness (by intro b earlier; exact Or.inr (Or.inl earlier))
  · split_ifs
    · trivial
    · simp only [chooseHard]
      split_ifs
      · exact chooseSpecial_hard_low _ _ _ _ ordered witness (by intro b earlier; exact Or.inr (Or.inl earlier))
      · by_cases minus : kind = .largeMinus
        · subst kind
          unfold chooseOutside
          split_ifs
          all_goals split
          all_goals first | exact Or.inl rfl | cases s.base.table.stage <;> trivial
        · have test : (kind == .largeMinus) = false := by simp [minus]
          rw [test]
          exact chooseEmpty_hard_low _ _ _ _ _ _ (by intro b empty; exact Or.inr (Or.inr empty))

theorem openFF_hard_low {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (barrier : Fin m) (s : State m ε ignored) (kind : FFKind) :
    (openFF classes s kind).hardLowOpening classes barrier := by
  cases kind
  all_goals simp only [openFF]
  all_goals first
    | (split <;> trivial)
    | (unfold chooseSpecial; split <;> trivial)
    | (split_ifs
       · unfold chooseOutside
         split_ifs
         all_goals split
         all_goals first | trivial | cases s.base.table.stage <;> trivial
       · unfold chooseSpecial; split <;> trivial)

theorem ownDispatch_hard_low {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (barrier : Fin m) (initial capacity : Fin m → ℝ)
    (s : State m ε ignored) (kind : ItemKind) (x : ℝ)
    (ordered : BinPool.Ordered s.base.physical.pool)
    (witness : barrier ∈ outside s.base.physical.pool) :
    (ownDispatch initial capacity classes s kind x).hardLowOpening classes barrier := by
  cases kind
  all_goals simp only [ownDispatch, ItemKind.ff, ItemKind.hard]
  case quarterPlus => exact hardDispatch_hard_low _ _ _ _ ordered witness
  case largeMinus => exact hardDispatch_hard_low _ _ _ _ ordered witness
  case largePlus => split_ifs <;> exact hardDispatch_hard_low _ _ _ _ ordered witness
  case large => split_ifs; trivial; unfold chooseSpecial; split <;> trivial
  case big => unfold chooseSpecial; split <;> trivial
  case top => split <;> trivial
  all_goals split
  all_goals first | trivial | exact openFF_hard_low _ _ _ _

theorem dispatch_hard_low {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (barrier : Fin m) (initial capacity : Fin m → ℝ)
    (s : State m ε ignored) (firstUse : List (Fin m)) (x : ℝ)
    (ordered : BinPool.Ordered s.base.physical.pool)
    (witness : barrier ∈ outside s.base.physical.pool) :
    (dispatch initial capacity classes s firstUse x).hardLowOpening classes barrier := by
  simp only [dispatch]
  split_ifs
  · trivial
  · split
    · trivial
    · exact ownDispatch_hard_low _ _ _ _ _ _ _ ordered witness
  · exact ownDispatch_hard_low _ _ _ _ _ _ _ ordered witness

end BinStretching.FillUpPolicy
