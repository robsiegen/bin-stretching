module

public import BinStretching.FillUpWeightAccounting

/-! # The actual dispatcher sends strictly large items to large methods -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

def Action.chargesLarge {m : ℕ} : Action m → Prop
  | .large _ | .ffPack .large _ _ | .ffOpen .large _ => True
  | .hardPack k _ | .hardStart k _ | .hardAdvance k _ _ => k ≠ .quarterPlus
  | _ => False

theorem nextStage_not_large {m : ℕ} (stage : FillUpStages.Stage) :
    ¬(nextStage (m := m) stage).chargesLarge := by cases stage <;> simp [nextStage, Action.chargesLarge]

theorem chooseSpecial_not_large {m : ℕ} (pool : BinPool.State m) (accept : Fin m → Action m)
    (notLarge : ∀ b, ¬(accept b).chargesLarge) : ¬(chooseSpecial pool accept).chargesLarge := by
  unfold chooseSpecial
  split <;> first | exact notLarge _ | simp [Action.chargesLarge]

theorem chooseOutside_not_large {m : ℕ} (classes : Classes m) (ε : ℝ)
    (stage : FillUpStages.Stage) (pool : BinPool.State m) (useLow : Bool) (accept : Fin m → Action m)
    (notLarge : ∀ b, ¬(accept b).chargesLarge) :
    ¬(chooseOutside classes ε stage pool useLow accept).chargesLarge := by
  unfold chooseOutside
  split_ifs
  all_goals split
  all_goals first | exact notLarge _ | exact nextStage_not_large _ | simp [Action.chargesLarge]

theorem chooseHard_not_large {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) (kind : HardKind)
    (phase : GroupSchedule.Phase) (accept : Fin m → Action m)
    (notLarge : ∀ b, ¬(accept b).chargesLarge) : ¬(chooseHard classes s kind phase accept).chargesLarge := by
  unfold chooseHard
  split_ifs
  · exact chooseSpecial_not_large _ _ notLarge
  · exact chooseOutside_not_large _ _ _ _ _ _ notLarge

theorem openFF_not_large {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) (kind : FFKind) (notLarge : kind ≠ .large) :
    ¬(openFF classes s kind).chargesLarge := by
  cases kind
  case large => contradiction
  case easy => simp only [openFF]; split <;> simp [Action.chargesLarge]
  case quarterMinus =>
    simp only [openFF]
    split_ifs
    · exact chooseOutside_not_large _ _ _ _ _ _ (by intro b; simp [Action.chargesLarge])
    · exact chooseSpecial_not_large _ _ (by intro b; simp [Action.chargesLarge])
  all_goals exact chooseSpecial_not_large _ _ (by intro b; simp [Action.chargesLarge])

theorem hardDispatch_quarter_not_large {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) :
    ¬(hardDispatch classes s .quarterPlus).chargesLarge := by
  unfold hardDispatch
  split
  · exact chooseSpecial_not_large _ _ (by intro b; simp [Action.chargesLarge])
  · split_ifs
    · simp [Action.chargesLarge]
    · exact chooseHard_not_large _ _ _ _ _ (by intro b; simp [Action.chargesLarge])

theorem ownDispatch_not_large {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (kind : ItemKind) (x : ℝ) (notLarge : kind ≠ .large)
    (notMinus : kind ≠ .largeMinus) (notPlus : kind ≠ .largePlus) :
    ¬(ownDispatch initial capacity classes s kind x).chargesLarge := by
  cases kind
  all_goals try contradiction
  all_goals simp only [ownDispatch, ItemKind.ff, ItemKind.hard]
  case quarterPlus => exact hardDispatch_quarter_not_large _ _
  case big => exact chooseSpecial_not_large _ _ (by intro b; simp [Action.chargesLarge])
  case top => split <;> simp [Action.chargesLarge]
  all_goals split
  all_goals first | exact openFF_not_large _ _ _ (by decide) | simp [Action.chargesLarge]

theorem dispatch_large_strict {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (firstUse : List (Fin m)) (x : ℝ)
    (large : (dispatch initial capacity classes s firstUse x).chargesLarge) : 6 + 2 * ε < x := by
  by_contra small
  have size : x ≤ 6 + 2 * ε := le_of_not_gt small
  have classified : classify ε (beta ε classes.betaInitial s.base.table.stage) s.base.table.stage x ≠ .large ∧
      classify ε (beta ε classes.betaInitial s.base.table.stage) s.base.table.stage x ≠ .largeMinus ∧
      classify ε (beta ε classes.betaInitial s.base.table.stage) s.base.table.stage x ≠ .largePlus := by
    unfold classify
    split_ifs <;> simp_all
  have excluded := ownDispatch_not_large initial capacity classes s _ x classified.1 classified.2.1 classified.2.2
  simp only [dispatch] at large
  split_ifs at large with stage removed
  · exact large
  · split at large
    · exact large
    · exact excluded large
  · exact excluded large

end BinStretching.FillUpPolicy
