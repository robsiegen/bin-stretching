module

public import BinStretching.BinPool

/-!
# Removal histories identify actual bins

The recorded sets of removed bins have exactly the removal-counter sizes.
Unused bins are disjoint from both histories. Across any interval, every
new outside removal belonged to the unused set at the interval's start.
-/

@[expose] public section

namespace BinStretching.BinPool

theorem erase_disjoint_insert {m : ℕ} (unused closed : Finset (Fin m)) (b : Fin m)
    (h : Disjoint unused closed) : Disjoint (unused.erase b) (insert b closed) := by
  apply Finset.disjoint_left.mpr
  intro i hi hic
  have hu := Finset.mem_erase.mp hi
  rcases Finset.mem_insert.mp hic with rfl | hic
  · exact hu.1 rfl
  · exact Finset.disjoint_left.mp h hu.2 hic

def Closed {m : ℕ} (s : State m) : Prop :=
  Disjoint s.unused s.closedSpecial ∧ Disjoint s.unused s.closedOutside ∧
    s.closedSpecial.card = s.removedSpecial ∧ s.closedOutside.card = s.removedOutside

theorem Step.closed {m : ℕ} {s t : State m} (h : Step s t) (hc : Closed s) : Closed t := by
  rcases hc with ⟨hds, hdo, hcs, hco⟩
  cases h with
  | touch => exact ⟨hds, hdo, hcs, hco⟩
  | promote => exact ⟨hds, hdo, hcs, hco⟩
  | removeSpecial b hu hd ht =>
    have hn : b ∉ s.closedSpecial := fun hb => Finset.disjoint_left.mp hds hu hb
    refine ⟨erase_disjoint_insert _ _ b hds,
      hdo.mono_left (Finset.erase_subset b s.unused), ?_, hco⟩
    change (insert b s.closedSpecial).card = s.removedSpecial + 1
    rw [Finset.card_insert_of_notMem hn, hcs]
  | removeOutside b hu hd ht =>
    have hn : b ∉ s.closedOutside := fun hb => Finset.disjoint_left.mp hdo hu hb
    refine ⟨hds.mono_left (Finset.erase_subset b s.unused),
      erase_disjoint_insert _ _ b hdo, hcs, ?_⟩
    change (insert b s.closedOutside).card = s.removedOutside + 1
    rw [Finset.card_insert_of_notMem hn, hco]

theorem Reachable.closed {m : ℕ} {unused special : Finset (Fin m)} {s : State m}
    (h : Reachable unused special s) : Closed s := by
  induction h with
  | initial => simp [Closed, BinPool.initial]
  | step _ hs ih => exact hs.closed ih

theorem Step.unused_subset {m : ℕ} {s t : State m} (h : Step s t) : t.unused ⊆ s.unused := by
  cases h with
  | touch => exact Finset.Subset.refl _
  | removeSpecial b => exact Finset.erase_subset b _
  | removeOutside b => exact Finset.erase_subset b _
  | promote => exact Finset.Subset.refl _

theorem Step.outside_mono {m : ℕ} {s t : State m} (h : Step s t) : s.closedOutside ⊆ t.closedOutside := by
  cases h with
  | touch => exact Finset.Subset.refl _
  | removeSpecial => exact Finset.Subset.refl _
  | removeOutside => exact Finset.subset_insert _ _
  | promote => exact Finset.Subset.refl _

theorem Step.new_outside_subset {m : ℕ} {s t : State m} (h : Step s t) :
    t.closedOutside \ s.closedOutside ⊆ s.unused := by
  cases h with
  | touch => simp [BinPool.touch]
  | removeSpecial => simp [BinPool.removeSpecial]
  | promote => simp [BinPool.promote]
  | removeOutside b hu hd ht =>
    intro i hi
    have hm := Finset.mem_sdiff.mp hi
    rcases Finset.mem_insert.mp hm.1 with rfl | hi
    · exact hu
    · exact False.elim (hm.2 hi)

inductive Steps {m : ℕ} : State m → State m → Prop
  | refl (s : State m) : Steps s s
  | next {s t u} : Steps s t → Step t u → Steps s u

theorem Steps.trans {m : ℕ} {s t u : State m} (h : Steps s t) (h' : Steps t u) : Steps s u := by
  induction h' with
  | refl => exact h
  | next _ step ih => exact Steps.next ih step

theorem Steps.reachable {m : ℕ} {unused special : Finset (Fin m)} {s t : State m}
    (h : Steps s t) (hs : Reachable unused special s) : Reachable unused special t := by
  induction h with
  | refl => exact hs
  | next _ step ih => exact Reachable.step ih step

theorem Steps.unused_subset {m : ℕ} {s t : State m} (h : Steps s t) : t.unused ⊆ s.unused := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | next _ step ih => exact step.unused_subset.trans ih

theorem Steps.outside_mono {m : ℕ} {s t : State m} (h : Steps s t) : s.closedOutside ⊆ t.closedOutside := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | next _ step ih => exact ih.trans step.outside_mono

theorem Steps.new_outside_subset {m : ℕ} {s t : State m} (h : Steps s t) :
    t.closedOutside \ s.closedOutside ⊆ s.unused := by
  induction h with
  | refl => simp
  | @next t u previous step ih =>
    intro i hi
    have hm := Finset.mem_sdiff.mp hi
    by_cases hit : i ∈ t.closedOutside
    · exact ih (Finset.mem_sdiff.mpr ⟨hit, hm.2⟩)
    · exact previous.unused_subset (step.new_outside_subset (Finset.mem_sdiff.mpr ⟨hm.1, hit⟩))

/-- The change in the outside-removal counter is exactly the number of
distinct bins in the corresponding interval set. -/
theorem Steps.outside_count {m : ℕ} {unused special : Finset (Fin m)} {s t : State m}
    (h : Steps s t) (hs : Reachable unused special s) :
    t.removedOutside = s.removedOutside + (t.closedOutside \ s.closedOutside).card := by
  have hc := (h.reachable hs).closed
  have hb := hs.closed
  have hd := Finset.card_sdiff_of_subset h.outside_mono
  have hle := Finset.card_le_card h.outside_mono
  have hsc := hb.2.2.2
  have htc := hc.2.2.2
  omega

end BinStretching.BinPool
