module

public import BinStretching.RuleOneMethods

/-! # Constructing the method traces one prescribed insertion at a time -/

@[expose] public section

namespace BinStretching.RuleOne

def FFKind.itemLower (ε : ℝ) (kind : FFKind) (x : ℝ) : Prop :=
  match kind with
  | .secondSmall => (9 - ε) / 2 ≤ x
  | .easy => 5 + 3 * ε ≤ x
  | .large => 6 + 2 * ε ≤ x
  | .quarterMinus => (10 + 6 * ε) / 3 ≤ x
  | _ => True

theorem own_lower_insert {n : ℕ} (own : Fin n → List ℝ) (j : Fin n) (x lower : ℝ)
    (old : ∀ i, ∀ y ∈ own i, lower ≤ y) (hx : lower ≤ x) :
    ∀ i, ∀ y ∈ Function.update own j (x :: own j) i, lower ≤ y := by
  intro i y hy
  by_cases he : i = j
  · subst i
    rw [Function.update_self] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact old j y hy
  · exact old i y (by simpa only [Function.update_of_ne he] using hy)

theorem FFConditions.after_insert {n : ℕ} {ε : ℝ} {kind : FFKind}
    {capacity upper released : Fin n → ℝ} {s : OrderedFirstFit.State n}
    (h : FFConditions ε kind capacity upper released s) (j : Fin n) (x : ℝ)
    (hx : kind.itemLower ε x) (opened : ℕ) :
    FFConditions ε kind capacity upper released (OrderedFirstFit.put s j x opened) := by
  cases kind with
  | firstSmall => exact h
  | quarter => exact h
  | quarterMinus =>
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, own_lower_insert s.own j x _ h.2.2.2.2 hx⟩
  | secondSmall => exact ⟨h.1, h.2.1, own_lower_insert s.own j x _ h.2.2 hx⟩
  | easy => exact ⟨h.1, h.2.1, own_lower_insert s.own j x _ h.2.2 hx⟩
  | large => exact ⟨h.1, own_lower_insert s.own j x _ h.2 hx⟩

def FFMethod.pack {ε : ℝ} {kind : FFKind} (a : FFMethod ε kind)
    (j : Fin a.n) (x : ℝ) (opened : j.val < a.state.opened) (nonneg : 0 ≤ x)
    (size : ∀ i, i ≤ j → x ≤ a.upper i) (lower : kind.itemLower ε x)
    (fits : (a.state.bins j).sum + x ≤ a.capacity j)
    (first : ∀ i, i < j → a.capacity i < (a.state.bins i).sum + x) : FFMethod ε kind where
  n := a.n
  capacity := a.capacity
  upper := a.upper
  released := a.released
  state := OrderedFirstFit.put a.state j x a.state.opened
  run := OrderedFirstFit.Run.pack a.run j x opened nonneg size fits first
  capacity_nonneg := a.capacity_nonneg
  released_nonneg := a.released_nonneg
  conditions := a.conditions.after_insert j x lower _

def FFMethod.openBin {ε : ℝ} {kind : FFKind} (a : FFMethod ε kind)
    (j : Fin a.n) (x : ℝ) (next : j.val = a.state.opened) (nonneg : 0 ≤ x)
    (size : ∀ i, i ≤ j → x ≤ a.upper i) (lower : kind.itemLower ε x)
    (fits : (a.state.bins j).sum + x ≤ a.capacity j)
    (first : ∀ i, i < j → a.capacity i < (a.state.bins i).sum + x) : FFMethod ε kind where
  n := a.n
  capacity := a.capacity
  upper := a.upper
  released := a.released
  state := OrderedFirstFit.put a.state j x (a.state.opened + 1)
  run := OrderedFirstFit.Run.openBin a.run j x next nonneg size fits first
  capacity_nonneg := a.capacity_nonneg
  released_nonneg := a.released_nonneg
  conditions := a.conditions.after_insert j x lower _

def FFMethod.extra {ε : ℝ} {kind : FFKind} (a : FFMethod ε kind)
    (j : Fin a.n) (x : ℝ) (closed : j.val + kind.keep < a.state.opened) (nonneg : 0 ≤ x)
    (fits : (a.state.bins j).sum + x ≤ a.capacity j) : FFMethod ε kind where
  n := a.n
  capacity := a.capacity
  upper := a.upper
  released := a.released
  state := ⟨a.state.opened, Function.update a.state.bins j (x :: a.state.bins j), a.state.own⟩
  run := OrderedFirstFit.Run.extra a.run j x closed nonneg fits
  capacity_nonneg := a.capacity_nonneg
  released_nonneg := a.released_nonneg
  conditions := by cases kind <;> exact a.conditions

def HardMethod.pack {ε : ℝ} {kind : HardKind} (a : HardMethod ε kind)
    (x : ℝ) (lower : kind.lower ε a.β ≤ x) (nonneg : 0 ≤ x)
    (room : a.state.active.length < kind.quota a.state.schedule.phase) : HardMethod ε kind where
  β := a.β
  beta_lower := a.beta_lower
  beta_upper := a.beta_upper
  items := x :: a.items
  state := {a.state with active := x :: a.state.active}
  run := QuotaGroups.Run.pack a.run x lower nonneg room

def HardMethod.advance {ε : ℝ} {kind : HardKind} (a : HardMethod ε kind)
    (next : GroupSchedule.State) (order : GroupSchedule.Step (kind.ratio ε a.β) a.state.schedule next)
    (full : a.state.active.length = kind.quota a.state.schedule.phase)
    (x : ℝ) (lower : kind.lower ε a.β ≤ x) (nonneg : 0 ≤ x) : HardMethod ε kind where
  β := a.β
  beta_lower := a.beta_lower
  beta_upper := a.beta_upper
  items := x :: a.items
  state := ⟨next, [x], a.state.closedVolume + a.state.active.sum⟩
  run := QuotaGroups.Run.advance a.run next order full x lower nonneg

end BinStretching.RuleOne
