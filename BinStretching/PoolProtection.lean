module

public import BinStretching.BinPoolHistory

/-! # A special bin can never subsequently be removed as an outside bin -/

@[expose] public section

namespace BinStretching.BinPool

def protectedBins {m : ℕ} (s : State m) : Finset (Fin m) := s.special ∪ s.closedSpecial

theorem Step.protected_mono {m : ℕ} {s t : State m} (h : Step s t) :
    protectedBins s ⊆ protectedBins t := by
  cases h with
  | touch => exact Finset.Subset.refl _
  | removeOutside => exact Finset.Subset.refl _
  | promote =>
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hi)
    · exact Finset.mem_union_right _ hi
  | removeSpecial b hu hd ht =>
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · by_cases he : i = b
      · subst i
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he, hi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hi)

theorem Step.protected_disjoint {m : ℕ} {s t : State m} (h : Step s t)
    (hc : Closed s) (hp : Disjoint (protectedBins s) s.closedOutside) :
    Disjoint (protectedBins t) t.closedOutside := by
  cases h with
  | touch => exact hp
  | removeSpecial b hu hd ht =>
    apply Finset.disjoint_left.mpr
    intro i hi ho
    apply Finset.disjoint_left.mp hp _ ho
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Finset.mem_union_left _ (Finset.mem_erase.mp hi).2
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_union_left _ hd
      · exact Finset.mem_union_right _ hi
  | removeOutside b hu hd ht =>
    apply Finset.disjoint_left.mpr
    intro i hi ho
    rcases Finset.mem_insert.mp ho with rfl | ho
    · rcases Finset.mem_union.mp hi with hi | hi
      · exact hd hi
      · exact Finset.disjoint_left.mp hc.1 hu hi
    · exact Finset.disjoint_left.mp hp hi ho
  | promote b hb first =>
    apply Finset.disjoint_left.mpr
    intro i hi ho
    rcases Finset.mem_union.mp hi with hi | hi
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · have hu : i ∈ s.unused := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1
        exact Finset.disjoint_left.mp hc.2.1 hu ho
      · exact Finset.disjoint_left.mp hp (Finset.mem_union_left _ hi) ho
    · exact Finset.disjoint_left.mp hp (Finset.mem_union_right _ hi) ho

theorem Reachable.protected_disjoint {m : ℕ} {unused special : Finset (Fin m)} {s : State m}
    (h : Reachable unused special s) : Disjoint (protectedBins s) s.closedOutside := by
  induction h with
  | initial => simp [protectedBins, BinPool.initial]
  | step previous step ih => exact step.protected_disjoint previous.closed ih

theorem Steps.protected_mono {m : ℕ} {s t : State m} (h : Steps s t) :
    protectedBins s ⊆ protectedBins t := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | next previous step ih => exact ih.trans step.protected_mono

/-- In particular, even a bin promoted during the interval cannot later
enter the outside-removal history. -/
theorem Steps.outside_not_special {m : ℕ} {unused special : Finset (Fin m)} {s t : State m}
    (h : Steps s t) (hs : Reachable unused special s) {i : Fin m}
    (hi : i ∈ t.closedOutside) : i ∉ s.special := by
  intro hd
  exact Finset.disjoint_left.mp (h.reachable hs).protected_disjoint
    (h.protected_mono (Finset.mem_union_left _ hd)) hi

end BinStretching.BinPool
