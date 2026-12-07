module

public import BinStretching.FillUpOwnershipAvoidance
public import BinStretching.FillUpJointCoverage

/-! # Before Stage 4 in the low-beta branch, empty bins go only to large-plus groups -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

def EarlyEmptyFamily : Family → Prop
  | .inl .quarterMinus | .inr (.inl .largeMinus) | .inr (.inl .quarterPlus) => True
  | _ => False

theorem chooseSpecial_avoids_all {m : ℕ} (families : Family → Prop) (bins : Finset (Fin m))
    (pool : BinPool.State m) (accept : Fin m → Action m)
    (accepts : ∀ b, (accept b).openingAvoids families bins) :
    (chooseSpecial pool accept).openingAvoids families bins := by
  unfold chooseSpecial
  split <;> first | exact accepts _ | trivial

theorem chooseOutside_avoids_all {m : ℕ} (families : Family → Prop) (bins : Finset (Fin m))
    (classes : Classes m) (ε : ℝ) (stage : FillUpStages.Stage) (pool : BinPool.State m)
    (useLow : Bool) (accept : Fin m → Action m)
    (accepts : ∀ b, (accept b).openingAvoids families bins) :
    (chooseOutside classes ε stage pool useLow accept).openingAvoids families bins := by
  unfold chooseOutside
  split_ifs
  all_goals split
  all_goals first | exact accepts _ | cases stage <;> trivial

theorem chooseSpecial_avoids_early {m : ℕ} (classes : Classes m) (barrier : Fin m)
    (pool : BinPool.State m) (accept : Fin m → Action m)
    (ordered : BinPool.Ordered pool) (witness : barrier ∈ outside pool)
    (beyond : ∀ b ∈ classes.empty, barrier < b)
    (accepts : ∀ b, b ∉ classes.empty → (accept b).openingAvoids EarlyEmptyFamily classes.empty) :
    (chooseSpecial pool accept).openingAvoids EarlyEmptyFamily classes.empty := by
  unfold chooseSpecial
  split
  · rename_i b chosen
    apply accepts b
    intro empty
    have earlier := special_before_outside pool ordered barrier witness b ((first_spec _ _).mp chosen).1
    exact (not_lt_of_ge earlier.le) (beyond b empty)
  · trivial

theorem chooseOutside_avoids_early {m : ℕ} (classes : Classes m) (ε : ℝ)
    (stage : FillUpStages.Stage) (pool : BinPool.State m) (accept : Fin m → Action m)
    (early : stage ≠ .four) (separate : Disjoint classes.lowKinds classes.empty)
    (accepts : ∀ b, b ∉ classes.empty → (accept b).openingAvoids EarlyEmptyFamily classes.empty) :
    (chooseOutside classes ε stage pool true accept).openingAvoids EarlyEmptyFamily classes.empty := by
  unfold chooseOutside
  rw [ite_eq_left ⟨rfl, early⟩]
  split
  · rename_i b chosen
    apply accepts b
    exact fun empty => Finset.disjoint_left.mp separate ((classes.low_spec _ _ _ _).mp
      ((last_spec _ _).mp chosen).1).2.2.2.1 empty
  · cases stage <;> trivial

theorem hardDispatch_avoids_unprotected {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (families : Family → Prop) (bins : Finset (Fin m)) (classes : Classes m)
    (s : State m ε ignored) (kind : HardKind) (notSelected : ¬families (.inr (.inl kind))) :
    (hardDispatch classes s kind).openingAvoids families bins := by
  unfold hardDispatch
  split
  · exact chooseSpecial_avoids_all _ _ _ _ (by intro b; exact fun selected => False.elim (notSelected selected))
  · split_ifs
    · trivial
    · simp only [chooseHard]
      split_ifs
      · exact chooseSpecial_avoids_all _ _ _ _ (by intro b; exact fun selected => False.elim (notSelected selected))
      · exact chooseOutside_avoids_all _ _ _ _ _ _ _ _ (by intro b; exact fun selected => False.elim (notSelected selected))

theorem hardDispatch_minus_avoids_early {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (barrier : Fin m) (s : State m ε ignored)
    (ordered : BinPool.Ordered s.base.physical.pool) (witness : barrier ∈ outside s.base.physical.pool)
    (beyond : ∀ b ∈ classes.empty, barrier < b) (separate : Disjoint classes.lowKinds classes.empty)
    (early : s.base.table.stage ≠ .four) :
    (hardDispatch classes s .largeMinus).openingAvoids EarlyEmptyFamily classes.empty := by
  unfold hardDispatch
  split
  · exact chooseSpecial_avoids_early _ _ _ _ ordered witness beyond (by intro b clear _; exact clear)
  · split_ifs
    · trivial
    · simp only [chooseHard]
      split_ifs
      · exact chooseSpecial_avoids_early _ _ _ _ ordered witness beyond (by intro b clear _; exact clear)
      · exact chooseOutside_avoids_early _ _ _ _ _ early separate (by intro b clear _; exact clear)

theorem openFF_avoids_early {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (barrier : Fin m) (s : State m ε ignored) (kind : FFKind)
    (ordered : BinPool.Ordered s.base.physical.pool) (witness : barrier ∈ outside s.base.physical.pool)
    (beyond : ∀ b ∈ classes.empty, barrier < b) (separate : Disjoint classes.lowKinds classes.empty)
    (early : s.base.table.stage ≠ .four) :
    (openFF classes s kind).openingAvoids EarlyEmptyFamily classes.empty := by
  cases kind
  case easy => simp only [openFF]; split <;> simp [Action.openingAvoids, EarlyEmptyFamily]
  case quarterMinus =>
    simp only [openFF]
    split_ifs
    · exact chooseOutside_avoids_early _ _ _ _ _ early separate (by intro b clear _; exact clear)
    · exact chooseSpecial_avoids_early _ _ _ _ ordered witness beyond (by intro b clear _; exact clear)
  all_goals exact chooseSpecial_avoids_all _ _ _ _ (by intro b; simp [Action.openingAvoids, EarlyEmptyFamily])

theorem ownDispatch_avoids_early {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (barrier : Fin m) (s : State m ε ignored)
    (kind : ItemKind) (x : ℝ) (notQuarterPlus : kind ≠ .quarterPlus)
    (ordered : BinPool.Ordered s.base.physical.pool) (witness : barrier ∈ outside s.base.physical.pool)
    (beyond : ∀ b ∈ classes.empty, barrier < b) (separate : Disjoint classes.lowKinds classes.empty)
    (early : s.base.table.stage ≠ .four) :
    (ownDispatch initial capacity classes s kind x).openingAvoids EarlyEmptyFamily classes.empty := by
  cases kind
  case quarterPlus => contradiction
  all_goals simp only [ownDispatch, ItemKind.ff, ItemKind.hard]
  case largeMinus => exact hardDispatch_minus_avoids_early _ _ _ ordered witness beyond separate early
  case largePlus => split_ifs <;> exact hardDispatch_avoids_unprotected _ _ _ _ _ (by simp [EarlyEmptyFamily])
  case large => split_ifs; trivial; exact chooseSpecial_avoids_all _ _ _ _ (by intro b; simp [Action.openingAvoids, EarlyEmptyFamily])
  case big => exact chooseSpecial_avoids_all _ _ _ _ (by intro b; simp [Action.openingAvoids, EarlyEmptyFamily])
  case top => split <;> simp [Action.openingAvoids, EarlyEmptyFamily]
  all_goals split
  all_goals first | trivial | exact openFF_avoids_early _ _ _ _ ordered witness beyond separate early

theorem beta_le_quarterF {ε β₀ : ℝ} (hε : Admissible ε) (lowBeta : β₀ ≤ (9 - ε) / 2)
    (stage : FillUpStages.Stage) : beta ε β₀ stage ≤ (9 - ε) / 2 := by
  cases stage
  all_goals first | exact (betaTwo_bounds hε).2 | exact (betaThree_branchA lowBeta).le

theorem dispatch_avoids_early {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (barrier : Fin m) (s : State m ε ignored)
    (firstUse : List (Fin m)) (x : ℝ) (hε : Admissible ε) (lowBeta : classes.betaInitial ≤ (9 - ε) / 2)
    (ordered : BinPool.Ordered s.base.physical.pool) (witness : barrier ∈ outside s.base.physical.pool)
    (beyond : ∀ b ∈ classes.empty, barrier < b) (separate : Disjoint classes.lowKinds classes.empty)
    (early : s.base.table.stage ≠ .four) :
    (dispatch initial capacity classes s firstUse x).openingAvoids EarlyEmptyFamily classes.empty := by
  have excluded := ownDispatch_avoids_early initial capacity classes barrier s
    (classify ε (beta ε classes.betaInitial s.base.table.stage) s.base.table.stage x) x
    (no_quarterPlus hε (beta_le_quarterF hε lowBeta s.base.table.stage)) ordered witness beyond separate early
  simp only [dispatch]
  split_ifs
  · trivial
  · split
    · trivial
    · exact excluded
  · exact excluded

end BinStretching.FillUpPolicy
