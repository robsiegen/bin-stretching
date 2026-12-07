module

public import BinStretching.FillUpAvailability
public import Mathlib.Data.Finset.Max

/-!
# Actual unused and special-bin sets

The pool records first use, removals, and promotions after initialization.
Only untouched outside bins may be promoted, in their fixed packing order.
The paper's two count identities and its untouched-prefix invariant follow
from these updates. Physical item lists and per-type open bins are linked
to this pool separately.
-/

@[expose] public section

namespace BinStretching.BinPool

structure State (m : ℕ) where
  unused : Finset (Fin m)
  special : Finset (Fin m)
  touched : Finset (Fin m)
  removedSpecial : ℕ
  removedOutside : ℕ
  promotions : ℕ
  closedSpecial : Finset (Fin m)
  closedOutside : Finset (Fin m)

def initial {m : ℕ} (unused special : Finset (Fin m)) : State m :=
  ⟨unused, special, ∅, 0, 0, 0, ∅, ∅⟩

def touch {m : ℕ} (s : State m) (b : Fin m) : State m :=
  { s with touched := insert b s.touched }

def removeSpecial {m : ℕ} (s : State m) (b : Fin m) : State m :=
  { s with
    unused := s.unused.erase b
    special := s.special.erase b
    removedSpecial := s.removedSpecial + 1
    closedSpecial := insert b s.closedSpecial }

def removeOutside {m : ℕ} (s : State m) (b : Fin m) : State m :=
  { s with
    unused := s.unused.erase b
    removedOutside := s.removedOutside + 1
    closedOutside := insert b s.closedOutside }

def promote {m : ℕ} (s : State m) (b : Fin m) : State m :=
  { s with special := insert b s.special, promotions := s.promotions + 1 }

def candidates {m : ℕ} (s : State m) : Finset (Fin m) :=
  (s.unused \ s.special) \ s.touched

/-- Untouched special bins precede every untouched outside bin. -/
def Ordered {m : ℕ} (s : State m) : Prop :=
  ∀ i ∈ s.unused, i ∉ s.touched → ∀ j ∈ s.special,
    j ∉ s.touched → i < j → i ∈ s.special

inductive Step {m : ℕ} : State m → State m → Prop
  | touch (s : State m) (b : Fin m) : Step s (touch s b)
  | removeSpecial (s : State m) (b : Fin m) (hu : b ∈ s.unused)
      (hd : b ∈ s.special) (ht : b ∈ s.touched) : Step s (removeSpecial s b)
  | removeOutside (s : State m) (b : Fin m) (hu : b ∈ s.unused)
      (hd : b ∉ s.special) (ht : b ∈ s.touched) : Step s (removeOutside s b)
  | promote (s : State m) (b : Fin m) (hb : b ∈ candidates s)
      (first : ∀ i ∈ candidates s, b ≤ i) : Step s (promote s b)

inductive Reachable {m : ℕ} (unused special : Finset (Fin m)) : State m → Prop
  | initial : Reachable unused special (initial unused special)
  | step {s t} : Reachable unused special s → Step s t → Reachable unused special t

theorem Step.special_subset {m : ℕ} {s t : State m} (h : Step s t)
    (hd : s.special ⊆ s.unused) : t.special ⊆ t.unused := by
  cases h with
  | touch => exact hd
  | removeSpecial b hu hb ht =>
    intro i hi
    have hm := Finset.mem_erase.mp hi
    exact Finset.mem_erase.mpr ⟨hm.1, hd hm.2⟩
  | removeOutside b hu hb ht =>
    intro i hi
    exact Finset.mem_erase.mpr ⟨by intro he; subst i; exact hb hi, hd hi⟩
  | promote b hb first =>
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1
    · exact hd hi

theorem Step.counts {m : ℕ} {s t : State m} (h : Step s t) :
    t.unused.card + t.removedSpecial + t.removedOutside =
      s.unused.card + s.removedSpecial + s.removedOutside ∧
    t.special.card + t.removedSpecial + s.promotions =
      s.special.card + s.removedSpecial + t.promotions := by
  cases h with
  | touch => exact ⟨rfl, rfl⟩
  | removeSpecial b hu hd ht =>
    simp only [BinPool.removeSpecial, Finset.card_erase_of_mem hu, Finset.card_erase_of_mem hd]
    have huc := Finset.card_pos.mpr ⟨b, hu⟩
    have hdc := Finset.card_pos.mpr ⟨b, hd⟩
    omega
  | removeOutside b hu hd ht =>
    simp only [BinPool.removeOutside, Finset.card_erase_of_mem hu]
    have huc := Finset.card_pos.mpr ⟨b, hu⟩
    exact ⟨by omega, trivial⟩
  | promote b hb first =>
    have hd := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
    simp only [BinPool.promote, Finset.card_insert_of_notMem hd]
    exact ⟨trivial, by omega⟩

theorem Step.ordered {m : ℕ} {s t : State m} (h : Step s t)
    (ho : Ordered s) : Ordered t := by
  cases h with
  | touch b =>
    intro i hi hit j hj hjt hij
    exact ho i hi (fun ht => hit (Finset.mem_insert_of_mem ht))
      j hj (fun ht => hjt (Finset.mem_insert_of_mem ht)) hij
  | removeSpecial b hu hd ht =>
    intro i hi hit j hj hjt hij
    have hi' := Finset.mem_erase.mp hi
    have hj' := Finset.mem_erase.mp hj
    exact Finset.mem_erase.mpr ⟨hi'.1, ho i hi'.2 hit j hj'.2 hjt hij⟩
  | removeOutside b hu hd ht =>
    intro i hi hit j hj hjt hij
    exact ho i (Finset.mem_erase.mp hi).2 hit j hj hjt hij
  | promote b hb first =>
    intro i hi hit j hj hjt hij
    rcases Finset.mem_insert.mp hj with rfl | hj
    · by_cases hid : i ∈ s.special
      · exact Finset.mem_insert_of_mem hid
      · have hc : i ∈ candidates s := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hi, hid⟩, hit⟩
        exact False.elim (not_lt_of_ge (first i hc) hij)
    · exact Finset.mem_insert_of_mem (ho i hi hit j hj hjt hij)

theorem Reachable.invariants {m : ℕ} {unused special : Finset (Fin m)}
    {s : State m} (h : Reachable unused special s) (hd : special ⊆ unused)
    (ho : Ordered (BinPool.initial unused special)) :
    s.special ⊆ s.unused ∧ Ordered s ∧
      s.unused.card + s.removedSpecial + s.removedOutside = unused.card ∧
      s.special.card + s.removedSpecial = special.card + s.promotions := by
  induction h with
  | initial => exact ⟨hd, ho, by simp [BinPool.initial], by simp [BinPool.initial]⟩
  | step previous step ih =>
    rcases ih with ⟨hd', ho', hu', hc'⟩
    rcases step.counts with ⟨hu, hc⟩
    exact ⟨step.special_subset hd', step.ordered ho', hu.trans hu', by omega⟩


end BinStretching.BinPool
