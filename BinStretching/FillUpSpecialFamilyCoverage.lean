module

public import BinStretching.FillUpEarlyStageCounts

/-! # Special-only families never cover targets beyond any surviving outside bin -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

def SpecialOnlyFamily : Family → Prop
  | .inl .firstSmall | .inl .secondSmall | .inl .quarter | .inl .large => True
  | _ => False

theorem chooseSpecial_avoids_beyond {m : ℕ} (families : Family → Prop) (bins : Finset (Fin m))
    (barrier : Fin m) (pool : BinPool.State m) (accept : Fin m → Action m)
    (ordered : BinPool.Ordered pool) (witness : barrier ∈ outside pool)
    (beyond : ∀ b ∈ bins, barrier < b)
    (accepts : ∀ b, b ∉ bins → (accept b).openingAvoids families bins) :
    (chooseSpecial pool accept).openingAvoids families bins := by
  unfold chooseSpecial
  split
  · rename_i b chosen
    apply accepts b
    intro member
    have earlier := special_before_outside pool ordered barrier witness b ((first_spec _ _).mp chosen).1
    exact (not_lt_of_ge earlier.le) (beyond b member)
  · trivial

theorem openFF_avoids_special_beyond {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (barrier : Fin m) (s : State m ε ignored) (kind : FFKind)
    (bins : Finset (Fin m)) (ordered : BinPool.Ordered s.base.physical.pool)
    (witness : barrier ∈ outside s.base.physical.pool) (beyond : ∀ b ∈ bins, barrier < b) :
    (openFF classes s kind).openingAvoids SpecialOnlyFamily bins := by
  cases kind
  case easy => exact openFF_avoids_unprotected _ _ _ _ _ (by simp [SpecialOnlyFamily])
  case quarterMinus => exact openFF_avoids_unprotected _ _ _ _ _ (by simp [SpecialOnlyFamily])
  all_goals exact chooseSpecial_avoids_beyond _ _ _ _ _ ordered witness beyond (by intro b clear _; exact clear)

theorem ownDispatch_avoids_special_beyond {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (barrier : Fin m) (s : State m ε ignored)
    (kind : ItemKind) (x : ℝ) (bins : Finset (Fin m)) (ordered : BinPool.Ordered s.base.physical.pool)
    (witness : barrier ∈ outside s.base.physical.pool) (beyond : ∀ b ∈ bins, barrier < b) :
    (ownDispatch initial capacity classes s kind x).openingAvoids SpecialOnlyFamily bins := by
  cases kind
  all_goals simp only [ownDispatch, ItemKind.ff, ItemKind.hard]
  case quarterPlus => exact hardDispatch_avoids_unprotected _ _ _ _ _ (by simp [SpecialOnlyFamily])
  case largeMinus => exact hardDispatch_avoids_unprotected _ _ _ _ _ (by simp [SpecialOnlyFamily])
  case largePlus => split_ifs <;> exact hardDispatch_avoids_unprotected _ _ _ _ _ (by simp [SpecialOnlyFamily])
  case large => split_ifs; trivial; exact chooseSpecial_avoids_beyond _ _ _ _ _ ordered witness beyond (by intro b clear _; exact clear)
  case big => exact chooseSpecial_avoids_all _ _ _ _ (by intro b; simp [Action.openingAvoids, SpecialOnlyFamily])
  case top => split <;> simp [Action.openingAvoids, SpecialOnlyFamily]
  all_goals split
  all_goals first | trivial | exact openFF_avoids_special_beyond _ _ _ _ _ ordered witness beyond

theorem dispatch_avoids_special_beyond {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (barrier : Fin m) (s : State m ε ignored)
    (firstUse : List (Fin m)) (x : ℝ) (bins : Finset (Fin m)) (ordered : BinPool.Ordered s.base.physical.pool)
    (witness : barrier ∈ outside s.base.physical.pool) (beyond : ∀ b ∈ bins, barrier < b) :
    (dispatch initial capacity classes s firstUse x).openingAvoids SpecialOnlyFamily bins := by
  simp only [dispatch]
  split_ifs
  · trivial
  · split
    · trivial
    · exact ownDispatch_avoids_special_beyond _ _ _ _ _ _ _ _ ordered witness beyond
  · exact ownDispatch_avoids_special_beyond _ _ _ _ _ _ _ _ ordered witness beyond

theorem Result.special_family_target_empty {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (target : Finset (Fin m)) (beyond : ∀ b ∈ target, barrier < b)
    (kind : Family) (selected : SpecialOnlyFamily kind) :
    target ∩ result.final.prepared.state.layout.owned kind = ∅ := by
  apply ownershipAvoids_inter_empty (result.bounded_stage_avoidance barrier SpecialOnlyFamily target 3
    (fun s firstUse x ordered witness _ => dispatch_avoids_special_beyond _ _ _ _ _ _ _ _ ordered witness beyond)
    witness (by cases result.final.prepared.state.base.table.stage <;> decide)) kind selected

end BinStretching.FillUpPolicy
