module

public import BinStretching.FillUpHardExecution
public import BinStretching.FillUpSimpleExecution

/-! # Progress outcomes and total selection before exhaustion -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

def Action.packedBin {m : ℕ} : Action m → Option (Fin m)
  | .removed b | .ffPack _ _ b | .ffOpen _ b | .hardPack _ b | .hardStart _ b |
    .hardAdvance _ _ b | .large b | .immediate b => some b
  | _ => none

def Progress {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs)
    (x : ℝ) (action : Action m) : Prop :=
  match action.packedBin with
  | some b => ∃ r' : Prepared initial capacity ignored initialΦ ε β₀ unused special sources (x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing b x ∧
      ActionTrace initial capacity ignored ε r.state r.firstUse [x] [action] r'.state r'.firstUse
  | none => match action with
      | .stageTwo => r.state.base.table.stage = .one ∧ r.state.funding.available.card < 3
      | .stageThree => r.state.base.table.stage = .two
      | .stageFour => r.state.base.table.stage = .three
      | _ => False

theorem nextStage_progress {m : ℕ} {ε initialΦ β₀ x : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs)
    (notOne : r.state.base.table.stage ≠ .one) (notFour : r.state.base.table.stage ≠ .four) :
    Progress r x (nextStage r.state.base.table.stage) := by
  cases he : r.state.base.table.stage <;> simp_all [nextStage, Progress, Action.packedBin]

theorem chooseSpecial_property {m : ℕ} (pool : BinPool.State m) (accept : Fin m → Action m)
    (P : Action m → Prop) (reserve : (special pool).Nonempty)
    (good : ∀ b, chooseSpecial pool accept = accept b → P (accept b)) : P (chooseSpecial pool accept) := by
  cases he : first (special pool) with
  | none => exact False.elim (reserve.ne_empty ((first_none _).mp he))
  | some b =>
    have chosen : chooseSpecial pool accept = accept b := by simp [chooseSpecial, he]
    rw [chosen]
    exact good b chosen

theorem chooseOutside_property {m : ℕ} (classes : Classes m) (ε : ℝ) (stage : FillUpStages.Stage)
    (pool : BinPool.State m) (low : Bool) (accept : Fin m → Action m) (P : Action m → Prop)
    (reserve : (classes.emptyOutside pool).Nonempty)
    (advance : stage ≠ .four → P (nextStage stage))
    (good : ∀ b, chooseOutside classes ε stage pool low accept = accept b → P (accept b)) :
    P (chooseOutside classes ε stage pool low accept) := by
  classical
  by_cases useLow : low = true ∧ stage ≠ .four
  · cases he : last (classes.low ε stage pool) with
    | none => simpa [chooseOutside, useLow, he] using advance useLow.2
    | some b =>
      have chosen : chooseOutside classes ε stage pool low accept = accept b := by simp [chooseOutside, useLow, he]
      rw [chosen]; exact good b chosen
  · cases he : first (classes.emptyOutside pool) with
    | none => exact False.elim (reserve.ne_empty ((first_none _).mp he))
    | some b =>
      have chosen : chooseOutside classes ε stage pool low accept = accept b := by simp [chooseOutside, useLow, he]
      rw [chosen]; exact good b chosen

theorem chooseHard_property {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) (kind : HardKind) (phase : GroupSchedule.Phase)
    (accept : Fin m → Action m) (P : Action m → Prop)
    (specialReserve : (special s.base.physical.pool).Nonempty)
    (emptyReserve : (classes.emptyOutside s.base.physical.pool).Nonempty)
    (advance : s.base.table.stage ≠ .four → P (nextStage s.base.table.stage))
    (good : ∀ b, chooseHard classes s kind phase accept = accept b → P (accept b)) :
    P (chooseHard classes s kind phase accept) := by
  classical
  unfold chooseHard at *
  split_ifs at * with inside
  · exact chooseSpecial_property _ _ P specialReserve good
  · exact chooseOutside_property classes ε s.base.table.stage s.base.physical.pool _ accept P emptyReserve advance good

end BinStretching.FillUpPolicy
