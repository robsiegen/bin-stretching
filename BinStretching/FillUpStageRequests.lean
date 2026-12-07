module

public import BinStretching.FillUpDispatch

/-! # A request for Stage 3 or 4 certifies that its preceding low set is empty -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

def Action.lowRequest {m : ℕ} (classes : Classes m) (ε : ℝ) (pool : BinPool.State m) : Action m → Prop
  | .stageThree => classes.low ε .two pool = ∅
  | .stageFour => classes.low ε .three pool = ∅
  | _ => True

theorem chooseOutside_low_request {m : ℕ} (classes : Classes m) (ε : ℝ)
    (stage : FillUpStages.Stage) (pool : BinPool.State m) (useLow : Bool)
    (accept : Fin m → Action m)
    (accepts : ∀ b, (accept b).lowRequest classes ε pool) :
    (chooseOutside classes ε stage pool useLow accept).lowRequest classes ε pool := by
  unfold chooseOutside
  split_ifs
  · split
    · exact accepts _
    · rename_i none
      have empty := (last_none _).mp none
      cases stage <;> first | exact empty | trivial
  · split
    · exact accepts _
    · trivial

theorem chooseSpecial_low_request {m : ℕ} (classes : Classes m) (ε : ℝ)
    (pool : BinPool.State m) (accept : Fin m → Action m)
    (accepts : ∀ b, (accept b).lowRequest classes ε pool) :
    (chooseSpecial pool accept).lowRequest classes ε pool := by
  unfold chooseSpecial
  split
  · exact accepts _
  · trivial

theorem hardDispatch_low_request {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) (kind : HardKind) :
    (hardDispatch classes s kind).lowRequest classes ε s.base.physical.pool := by
  unfold hardDispatch
  split
  · exact chooseSpecial_low_request _ _ _ _ (by intro b; trivial)
  · split_ifs
    · trivial
    · simp only [chooseHard]
      split_ifs
      · exact chooseSpecial_low_request _ _ _ _ (by intro b; trivial)
      · exact chooseOutside_low_request _ _ _ _ _ _ (by intro b; trivial)

theorem openFF_low_request {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) (kind : FFKind) :
    (openFF classes s kind).lowRequest classes ε s.base.physical.pool := by
  cases kind
  case easy => simp only [openFF]; split <;> trivial
  case quarterMinus =>
    simp only [openFF]
    split_ifs
    · exact chooseOutside_low_request _ _ _ _ _ _ (by intro b; trivial)
    · exact chooseSpecial_low_request _ _ _ _ (by intro b; trivial)
  all_goals exact chooseSpecial_low_request _ _ _ _ (by intro b; trivial)

theorem ownDispatch_low_request {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (kind : ItemKind) (x : ℝ) :
    (ownDispatch initial capacity classes s kind x).lowRequest classes ε s.base.physical.pool := by
  cases kind
  all_goals simp only [ownDispatch, ItemKind.ff, ItemKind.hard]
  case quarterPlus => exact hardDispatch_low_request _ _ _
  case largeMinus => exact hardDispatch_low_request _ _ _
  case largePlus => split_ifs <;> exact hardDispatch_low_request _ _ _
  case large =>
    split_ifs
    · trivial
    · exact chooseSpecial_low_request _ _ _ _ (by intro b; trivial)
  case big => exact chooseSpecial_low_request _ _ _ _ (by intro b; trivial)
  case top => split <;> trivial
  all_goals split
  all_goals first | trivial | exact openFF_low_request _ _ _

theorem dispatch_low_request {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (firstUse : List (Fin m)) (x : ℝ) :
    (dispatch initial capacity classes s firstUse x).lowRequest classes ε s.base.physical.pool := by
  simp only [dispatch]
  split_ifs
  · trivial
  · split
    · trivial
    · exact ownDispatch_low_request _ _ _ _ _ _
  · exact ownDispatch_low_request _ _ _ _ _ _

end BinStretching.FillUpPolicy
