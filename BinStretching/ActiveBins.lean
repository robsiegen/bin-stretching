module

public import BinStretching.FillUpStages

/-!
# Disjoint per-type active bins

These finite-set identities describe opening one fresh bin, retaining the
allowed recent bins of its type, and removing the other old entries.
They also describe clearing selected types at stage changes.
-/

@[expose] public section

namespace BinStretching.FillUpStages

def activeBins {ι : Type*} [DecidableEq ι] (active : Kind → Finset ι) : Finset ι :=
  Finset.univ.biUnion active

def Separate {ι : Type*} (active : Kind → Finset ι) : Prop :=
  Pairwise (fun k l => Disjoint (active k) (active l))

theorem replace_separate {ι : Type*} [DecidableEq ι]
    (active : Kind → Finset ι) (hd : Separate active) (kind : Kind) (bin : ι)
    (fresh : bin ∉ activeBins active) (next : Finset ι)
    (kept : next ⊆ insert bin (active kind)) :
    Separate (Function.update active kind next) := by
  have hn : ∀ k, k ≠ kind → Disjoint next (active k) := by
    intro k hk
    apply Finset.disjoint_left.mpr
    intro i hin hik
    rcases Finset.mem_insert.mp (kept hin) with rfl | hi
    · exact fresh (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hik⟩)
    · exact Finset.disjoint_left.mp (hd (Ne.symm hk)) hi hik
  intro k l hkl
  by_cases hk : k = kind
  · subst k
    rw [Function.update_self, Function.update_of_ne (Ne.symm hkl)]
    exact hn l (Ne.symm hkl)
  by_cases hl : l = kind
  · subst l
    rw [Function.update_of_ne hk, Function.update_self]
    exact (hn k hk).symm
  rw [Function.update_of_ne hk, Function.update_of_ne hl]
  exact hd hkl

theorem replace_activeBins {ι : Type*} [DecidableEq ι]
    (active : Kind → Finset ι) (hd : Separate active) (kind : Kind) (bin : ι)
    (next : Finset ι) (contains : bin ∈ next) (kept : next ⊆ insert bin (active kind)) :
    activeBins (Function.update active kind next) =
      insert bin (activeBins active \ (active kind \ next)) := by
  ext i
  constructor
  · intro hi
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hi
    by_cases he : k = kind
    · subst k
      rw [Function.update_self] at hik
      rcases Finset.mem_insert.mp (kept hik) with rfl | hold
      · exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨kind, Finset.mem_univ _, hold⟩,
          fun hr => (Finset.mem_sdiff.mp hr).2 hik⟩
    · rw [Function.update_of_ne he] at hik
      apply Finset.mem_insert_of_mem
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hk, hik⟩, ?_⟩
      intro hr
      exact Finset.disjoint_left.mp (hd he) hik (Finset.mem_sdiff.mp hr).1
  · intro hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_biUnion.mpr ⟨kind, Finset.mem_univ _, by simpa using contains⟩
    · have hm := Finset.mem_sdiff.mp hi
      obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hm.1
      refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
      by_cases he : k = kind
      · subst k
        rw [Function.update_self]
        by_contra hn
        exact hm.2 (Finset.mem_sdiff.mpr ⟨hik, hn⟩)
      · rw [Function.update_of_ne he]
        exact hik

theorem remove_activeBins {ι : Type*} [DecidableEq ι]
    (active : Kind → Finset ι) (removed : Finset ι) :
    activeBins (fun k => active k \ removed) = activeBins active \ removed := by
  ext i
  constructor
  · intro hi
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hi
    have hm := Finset.mem_sdiff.mp hik
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hk, hm.1⟩, hm.2⟩
  · intro hi
    have hm := Finset.mem_sdiff.mp hi
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp hm.1
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_sdiff.mpr ⟨hik, hm.2⟩⟩

theorem remove_separate {ι : Type*} [DecidableEq ι]
    (active : Kind → Finset ι) (hd : Separate active) (removed : Finset ι) :
    Separate (fun k => active k \ removed) := by
  intro k l hkl
  exact (hd hkl).mono (Finset.sdiff_subset) (Finset.sdiff_subset)

def clearActive {ι : Type*} (active : Kind → Finset ι) (kinds : Finset Kind) : Kind → Finset ι :=
  fun kind => if kind ∈ kinds then ∅ else active kind

theorem clearActive_eq_remove {ι : Type*} [DecidableEq ι]
    (active : Kind → Finset ι) (hd : Separate active) (kinds : Finset Kind) :
    clearActive active kinds = fun k => active k \ kinds.biUnion active := by
  funext k
  ext i
  by_cases hk : k ∈ kinds
  · simp only [clearActive, hk, ↓reduceIte, Finset.mem_sdiff]
    constructor
    · intro hi
      simp at hi
    · intro hi
      exact False.elim (hi.2 (Finset.mem_biUnion.mpr ⟨k, hk, hi.1⟩))
  · simp only [clearActive, hk, ↓reduceIte, Finset.mem_sdiff]
    constructor
    · intro hi
      refine ⟨hi, ?_⟩
      intro hr
      obtain ⟨l, hl, hil⟩ := Finset.mem_biUnion.mp hr
      have hkl : k ≠ l := by intro he; subst l; exact hk hl
      exact Finset.disjoint_left.mp (hd hkl) hi hil
    · exact And.left

end BinStretching.FillUpStages
