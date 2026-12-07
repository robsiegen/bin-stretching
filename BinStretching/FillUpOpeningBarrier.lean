module

public import BinStretching.FillUpCoverageBarrier

/-! # The dispatcher opens only grouped methods beyond a surviving witness -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

def Action.boundedOpening {m : ℕ} (b : Fin m) : Action m → Prop
  | .ffOpen kind c => kind = .quarterMinus ∨ c ≤ b
  | .large c | .immediate c => c ≤ b
  | _ => True

theorem nextStage_bounded {m : ℕ} (b : Fin m) (stage : FillUpStages.Stage) :
    (nextStage (m := m) stage).boundedOpening b := by cases stage <;> trivial

theorem chooseSpecial_bounded {m : ℕ} (b : Fin m) (pool : BinPool.State m)
    (accept : Fin m → Action m) (ordered : BinPool.Ordered pool) (witness : b ∈ outside pool)
    (accepts : ∀ c, c ≤ b → (accept c).boundedOpening b) :
    (chooseSpecial pool accept).boundedOpening b := by
  unfold chooseSpecial
  split
  · rename_i c chosen
    exact accepts c (special_before_outside pool ordered b witness c ((first_spec _ _).mp chosen).1).le
  · trivial

theorem chooseOutside_bounded {m : ℕ} (b : Fin m) (classes : Classes m) (ε : ℝ)
    (stage : FillUpStages.Stage) (pool : BinPool.State m) (useLow : Bool) (accept : Fin m → Action m)
    (accepts : ∀ c, (accept c).boundedOpening b) :
    (chooseOutside classes ε stage pool useLow accept).boundedOpening b := by
  unfold chooseOutside
  split_ifs
  all_goals split
  all_goals first | exact accepts _ | exact nextStage_bounded _ _ | trivial

theorem hardDispatch_bounded {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (b : Fin m) (classes : Classes m) (s : State m ε ignored) (kind : HardKind) :
    (hardDispatch classes s kind).boundedOpening b := by
  unfold hardDispatch
  split
  · unfold chooseSpecial; split <;> trivial
  · split_ifs
    · trivial
    · simp only [chooseHard]
      split_ifs
      · unfold chooseSpecial; split <;> trivial
      · exact chooseOutside_bounded _ _ _ _ _ _ _ (by intro c; trivial)

theorem openFF_bounded {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (b : Fin m) (classes : Classes m) (s : State m ε ignored) (kind : FFKind)
    (ordered : BinPool.Ordered s.base.physical.pool) (witness : b ∈ outside s.base.physical.pool)
    (notPair : b ∉ classes.pairs) (nonempty : b ∉ classes.empty) :
    (openFF classes s kind).boundedOpening b := by
  cases kind
  case easy =>
    simp only [openFF]
    split
    · rename_i c chosen
      exact Or.inr (classes.chooseEasy_le_witness _ ordered b witness notPair nonempty c chosen)
    · trivial
  case quarterMinus =>
    simp only [openFF]
    split_ifs
    · exact chooseOutside_bounded _ _ _ _ _ _ _ (by intro c; exact Or.inl rfl)
    · exact chooseSpecial_bounded _ _ _ ordered witness (by intro c _; exact Or.inl rfl)
  all_goals exact chooseSpecial_bounded _ _ _ ordered witness (by intro c bound; exact Or.inr bound)

theorem ownDispatch_bounded {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (b : Fin m) (initial capacity : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (kind : ItemKind) (x : ℝ) (ordered : BinPool.Ordered s.base.physical.pool)
    (witness : b ∈ outside s.base.physical.pool) (notPair : b ∉ classes.pairs) (nonempty : b ∉ classes.empty) :
    (ownDispatch initial capacity classes s kind x).boundedOpening b := by
  cases kind
  all_goals simp only [ownDispatch, ItemKind.ff, ItemKind.hard]
  case quarterPlus => exact hardDispatch_bounded _ _ _ _
  case largeMinus => exact hardDispatch_bounded _ _ _ _
  case largePlus => split_ifs <;> exact hardDispatch_bounded _ _ _ _
  case large =>
    split_ifs
    · trivial
    · exact chooseSpecial_bounded _ _ _ ordered witness (by intro c bound; exact bound)
  case big => exact chooseSpecial_bounded _ _ _ ordered witness (by intro c bound; exact bound)
  case top =>
    split
    · rename_i c chosen
      exact classes.chooseEasy_le_witness _ ordered b witness notPair nonempty c chosen
    · trivial
  all_goals split
  all_goals first | trivial | exact openFF_bounded _ _ _ _ ordered witness notPair nonempty

theorem dispatch_bounded {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (b : Fin m) (initial capacity : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (firstUse : List (Fin m)) (x : ℝ) (ordered : BinPool.Ordered s.base.physical.pool)
    (witness : b ∈ outside s.base.physical.pool) (notPair : b ∉ classes.pairs) (nonempty : b ∉ classes.empty) :
    (dispatch initial capacity classes s firstUse x).boundedOpening b := by
  simp only [dispatch]
  split_ifs
  · trivial
  · split
    · trivial
    · exact ownDispatch_bounded _ _ _ _ _ _ _ ordered witness notPair nonempty
  · exact ownDispatch_bounded _ _ _ _ _ _ _ ordered witness notPair nonempty

end BinStretching.FillUpPolicy
