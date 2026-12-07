module

public import BinStretching.QuarterMinusPrefixes
public import BinStretching.SimplePrefixes
public import BinStretching.HardGroupPrefixes
public import BinStretching.CappedFirstFit

/-!
# The prescribed methods as separate execution traces

There is exactly one Stage-1 quarter account and one Stage-1 large account.
The two large-plus periods have distinct traces. No constructor assumes a
volume guarantee; the guarantees below follow from the corresponding runs.
-/

@[expose] public section

namespace BinStretching.RuleOne

open scoped BigOperators

inductive FFKind where
  | firstSmall | secondSmall | easy | quarter | large | quarterMinus
  deriving DecidableEq

instance : Fintype FFKind where
  elems := {.firstSmall, .secondSmall, .easy, .quarter, .large, .quarterMinus}
  complete := by intro k; cases k <;> simp

def FFKind.keep : FFKind → ℕ
  | .firstSmall => 2
  | _ => 1

def FFKind.funding : FFKind → ℕ
  | .quarter => 1
  | .large => 3
  | _ => 0

noncomputable def FFKind.loss (ε : ℝ) : FFKind → ℝ
  | .quarter => 2 * (12 + 4 * ε) / 3
  | _ => 0

def FFConditions {n : ℕ} (ε : ℝ) (kind : FFKind)
    (capacity upper released : Fin n → ℝ) (s : OrderedFirstFit.State n) : Prop :=
  match kind with
  | .firstSmall => upper = (fun _ => (10 + 6 * ε) / 3) ∧
      (∀ i, 10 + 6 * ε ≤ capacity i) ∧ Monotone (fun i => min (capacity i) (12 + 4 * ε)) ∧
      (∀ i, 12 + 4 * ε ≤ capacity i + released i)
  | .secondSmall => upper = (fun _ => 5 + 3 * ε) ∧
      (∀ i, 10 + 6 * ε ≤ capacity i) ∧
      (∀ i, ∀ x ∈ s.own i, (9 - ε) / 2 ≤ x)
  | .easy => upper = (fun _ => 6 + 2 * ε) ∧
      (∀ i, 12 + 4 * ε ≤ capacity i) ∧
      (∀ i, ∀ x ∈ s.own i, 5 + 3 * ε ≤ x)
  | .quarter => upper = (fun _ => (9 - ε) / 2) ∧
      (∀ i, 10 + 6 * ε ≤ capacity i) ∧ Monotone (fun i => min (capacity i) (12 + 4 * ε)) ∧
      (∀ i, 12 + 4 * ε ≤ capacity i + released i)
  | .large => upper = (fun _ => 9 - ε) ∧
      (∀ i, ∀ x ∈ s.own i, 6 + 2 * ε ≤ x)
  | .quarterMinus => (∀ i, 0 ≤ upper i) ∧ (∀ i, upper i ≤ (9 - ε) / 2) ∧
      (∀ i, i.val % 4 < 3 → 12 + 4 * ε ≤ capacity i + released i) ∧
      (∀ i, i.val % 4 = 3 → 3 * upper i ≤ capacity i) ∧
      (∀ i, ∀ x ∈ s.own i, (10 + 6 * ε) / 3 ≤ x)

structure FFMethod (ε : ℝ) (kind : FFKind) where
  n : ℕ
  capacity : Fin n → ℝ
  upper : Fin n → ℝ
  released : Fin n → ℝ
  state : OrderedFirstFit.State n
  run : OrderedFirstFit.Run kind.keep capacity upper state
  capacity_nonneg : ∀ i, 0 ≤ capacity i
  released_nonneg : ∀ i, 0 ≤ released i
  conditions : FFConditions ε kind capacity upper released state

def FFMethod.removed {ε : ℝ} {kind : FFKind} (a : FFMethod ε kind) : ℕ :=
  a.state.opened - kind.keep

noncomputable def FFMethod.volume {ε : ℝ} {kind : FFKind} (a : FFMethod ε kind) : ℝ :=
  OrderedFirstFit.volume a.released a.state

theorem FFMethod.prefix {ε : ℝ} (hε : Admissible ε) (kind : FFKind) (a : FFMethod ε kind) :
    (9 - ε) * (a.removed : ℝ) - kind.loss ε ≤ a.volume + (kind.funding : ℝ) * (a.state.opened : ℝ) := by
  obtain ⟨n, capacity, upper, released, state, run, hc, hr, conditions⟩ := a
  cases kind with
  | firstSmall =>
    rcases conditions with ⟨rfl, hc', hm, hb⟩
    simpa [FFMethod.removed, FFMethod.volume, FFKind.keep, FFKind.loss, FFKind.funding] using
      run.firstSmall_capped hε hc' hr hm hb
  | secondSmall =>
    rcases conditions with ⟨rfl, hc', hs⟩
    simpa [FFMethod.removed, FFMethod.volume, FFKind.keep, FFKind.loss, FFKind.funding] using
      run.secondSmall hε hc' hr hs
  | easy =>
    rcases conditions with ⟨rfl, hc', hs⟩
    simpa [FFMethod.removed, FFMethod.volume, FFKind.keep, FFKind.loss, FFKind.funding] using
      run.easy hε hc' hr hs
  | quarter =>
    rcases conditions with ⟨rfl, hc', hm, hb⟩
    simpa [FFMethod.removed, FFMethod.volume, FFKind.keep, FFKind.loss, FFKind.funding] using
      run.stageOneQuarter_capped hε hc' hr hm hb
  | large =>
    rcases conditions with ⟨rfl, hs⟩
    simpa [FFMethod.removed, FFMethod.volume, FFKind.keep, FFKind.loss, FFKind.funding] using
      run.stageOneLarge hε hc hr hs
  | quarterMinus =>
    rcases conditions with ⟨hu, hub, hb, hl, _⟩
    simpa [FFMethod.removed, FFMethod.volume, FFKind.keep, FFKind.loss, FFKind.funding] using
      run.quarterMinus hε hc hu hub hr hb hl

inductive HardKind where
  | quarterPlus | largeMinus | largePlusBefore | largePlusAfter
  deriving DecidableEq

instance : Fintype HardKind where
  elems := {.quarterPlus, .largeMinus, .largePlusBefore, .largePlusAfter}
  complete := by intro k; cases k <;> simp

noncomputable def HardKind.ratio (ε β : ℝ) : HardKind → ℝ
  | .quarterPlus => 4
  | .largeMinus => 1
  | .largePlusBefore | .largePlusAfter => (18 - 2 * ε) / β - 2

def HardKind.quota : HardKind → GroupSchedule.Phase → ℕ
  | .quarterPlus => quarterPlusQuota
  | _ => largeQuota

noncomputable def HardKind.lower (ε β : ℝ) : HardKind → ℝ
  | .quarterPlus => (18 - 2 * ε - β) / 3
  | .largeMinus => 6 + 2 * ε
  | .largePlusBefore | .largePlusAfter => (18 - 2 * ε - β) / 2

structure HardMethod (ε : ℝ) (kind : HardKind) where
  β : ℝ
  beta_lower : (if kind = .quarterPlus then (9 - ε) / 2 else 4 - 4 * ε) ≤ β
  beta_upper : β ≤ 6 - 6 * ε
  items : List ℝ
  state : QuotaGroups.State
  run : QuotaGroups.Run (kind.ratio ε β) kind.quota (kind.lower ε β) items state

def HardMethod.removed {ε : ℝ} {kind : HardKind} (a : HardMethod ε kind) : ℕ :=
  a.state.schedule.special + a.state.schedule.outside

theorem HardMethod.prefix {ε : ℝ} (hε : Admissible ε) (kind : HardKind) (a : HardMethod ε kind) :
    (9 - ε) * (a.removed : ℝ) ≤ a.items.sum := by
  cases kind with
  | quarterPlus =>
    have hp := quarterPlus_prefix_volume hε (by simpa using a.beta_lower) a.beta_upper a.run
    simpa [HardMethod.removed, Nat.cast_add] using hp
  | largeMinus =>
    simpa [HardMethod.removed, Nat.cast_add] using largeMinus_prefix_volume hε a.run
  | largePlusBefore =>
    have hp := largePlus_prefix_volume hε (by simpa using a.beta_lower) a.beta_upper a.run
    simpa [HardMethod.removed, Nat.cast_add] using hp
  | largePlusAfter =>
    have hp := largePlus_prefix_volume hε (by simpa using a.beta_lower) a.beta_upper a.run
    simpa [HardMethod.removed, Nat.cast_add] using hp

abbrev Family := FFKind ⊕ (HardKind ⊕ Unit)

structure Methods (ε : ℝ) where
  ff : (k : FFKind) → FFMethod ε k
  hard : (k : HardKind) → HardMethod ε k
  immediate : List ℝ
  immediate_size : ∀ x ∈ immediate, 9 - ε ≤ x

def Methods.removed {ε : ℝ} (a : Methods ε) : Family → ℕ
  | .inl k => (a.ff k).removed
  | .inr (.inl k) => (a.hard k).removed
  | .inr (.inr _) => a.immediate.length

noncomputable def Methods.volume {ε : ℝ} (a : Methods ε) : Family → ℝ
  | .inl k => (a.ff k).volume
  | .inr (.inl k) => (a.hard k).items.sum
  | .inr (.inr _) => a.immediate.sum

noncomputable def familyLoss (ε : ℝ) : Family → ℝ
  | .inl k => k.loss ε
  | _ => 0

noncomputable def Methods.funding {ε : ℝ} (a : Methods ε) : Family → ℝ
  | .inl k => (k.funding : ℝ) * ((a.ff k).state.opened : ℝ)
  | _ => 0

theorem Methods.prefix {ε : ℝ} (hε : Admissible ε) (a : Methods ε) (k : Family) :
    (9 - ε) * (a.removed k : ℝ) - familyLoss ε k ≤ a.volume k + a.funding k := by
  rcases k with k | (k | k)
  · exact (a.ff k).prefix hε k
  · simpa [Methods.removed, Methods.volume, Methods.funding, familyLoss] using (a.hard k).prefix hε k
  · have hp := list_length_mul_le_sum a.immediate (9 - ε) a.immediate_size
    simpa [Methods.removed, Methods.volume, Methods.funding, familyLoss, mul_comm] using hp

theorem familyLoss_sum (ε : ℝ) : (∑ k, familyLoss ε k) = 2 * (12 + 4 * ε) / 3 := by
  have he : (fun k : FFKind => k.loss ε) =
      (fun k => if k = .quarter then 2 * (12 + 4 * ε) / 3 else 0) := by
    funext k
    cases k <;> simp [FFKind.loss]
  simp only [familyLoss, Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
  rw [he]
  simp

theorem Methods.funding_sum {ε : ℝ} (a : Methods ε) :
    (∑ k, a.funding k) = ((a.ff .quarter).state.opened : ℝ) + 3 * ((a.ff .large).state.opened : ℝ) := by
  have hfn : (fun k : FFKind => (k.funding : ℝ) * ((a.ff k).state.opened : ℝ)) =
      (fun k => (if k = .quarter then ((a.ff .quarter).state.opened : ℝ) else 0) +
        (if k = .large then 3 * ((a.ff .large).state.opened : ℝ) else 0)) := by
    funext k
    cases k <;> simp [FFKind.funding]
  simp only [Methods.funding, Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
  rw [hfn, Finset.sum_add_distrib]
  simp

end BinStretching.RuleOne
