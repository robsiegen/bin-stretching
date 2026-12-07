module

public import BinStretching.ActiveBins
public import BinStretching.PhysicalRemovals

/-!
# Linking the active table to physical half-full bins

The table entries are disjoint, their union is exactly the physical
half-full set, and types that always use special bins have entries there.
Consequently the table's eight/five bounds apply to actual physical bins.
Clearing types is implemented by a real removal batch, preserving credit.
-/

@[expose] public section

namespace BinStretching.PhysicalPool

open FillUpStages (Kind activeBins Separate outsideKinds clearActive)

structure Tracks {m : ℕ} (table : FillUpStages.State (Fin m)) (s : State m) : Prop where
  separate : Separate table.active
  half : activeBins table.active = halfFull s
  inside : ∀ kind, kind ∉ outsideKinds → table.active kind ⊆ s.pool.special

theorem Tracks.initial {m : ℕ} (unused special : Finset (Fin m))
    (ignored : Fin m → ℝ) (initialΦ : ℝ) :
    Tracks ⟨.one, fun _ => ∅, ∅, ∅⟩ (PhysicalPool.initial unused special ignored initialΦ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k l hkl
    simp
  · simp [activeBins, halfFull, PhysicalPool.initial, BinPool.initial]
    ext i
    simp
  · intro kind hk
    exact Finset.empty_subset _

theorem Tracks.half_full_bound {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    (h : Tracks table s) (ht : FillUpStages.Reachable table) : (halfFull s).card ≤ 8 := by
  rw [← h.half]
  exact ht.half_full_bound

theorem Tracks.outside_subset {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    (h : Tracks table s) : halfFull s \ s.pool.special ⊆ outsideKinds.biUnion table.active := by
  intro i hi
  have hm := Finset.mem_sdiff.mp hi
  have ha : i ∈ activeBins table.active := by rw [h.half]; exact hm.1
  obtain ⟨kind, hk, hik⟩ := Finset.mem_biUnion.mp ha
  have hkind : kind ∈ outsideKinds := by
    by_contra hn
    exact hm.2 (h.inside kind hn hik)
  exact Finset.mem_biUnion.mpr ⟨kind, hkind, hik⟩

theorem Tracks.outside_half_bound {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    (h : Tracks table s) (ht : FillUpStages.Reachable table) :
    (halfFull s \ s.pool.special).card ≤ 5 :=
  (Finset.card_le_card h.outside_subset).trans ht.outside_half_bound

theorem Tracks.removal_available {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    (h : Tracks table s) (kinds : Finset Kind) :
    kinds.biUnion table.active ⊆ s.pool.unused ∧ kinds.biUnion table.active ⊆ s.pool.touched := by
  have hm : kinds.biUnion table.active ⊆ halfFull s := by
    intro i hi
    obtain ⟨kind, hk, hik⟩ := Finset.mem_biUnion.mp hi
    rw [← h.half]
    exact Finset.mem_biUnion.mpr ⟨kind, Finset.mem_univ _, hik⟩
  exact ⟨fun i hi => (Finset.mem_inter.mp (hm hi)).1,
    fun i hi => (Finset.mem_inter.mp (hm hi)).2⟩

theorem Tracks.after_remove {m : ℕ} {table next : FillUpStages.State (Fin m)}
    (packing : CreditedPacking.State m) {s t : BinPool.State m} {removed : Finset (Fin m)}
    (h : Tracks table ⟨packing, s⟩) (hb : BinPool.RemovalBatch removed s t)
    (hactive : next.active = fun kind => table.active kind \ removed) :
    Tracks next ⟨packing, t⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hactive]
    exact FillUpStages.remove_separate table.active h.separate removed
  · rw [hactive, FillUpStages.remove_activeBins, h.half, halfFull_after_removal hb]
  · intro kind hk i hi
    rw [hactive] at hi
    have hm := Finset.mem_sdiff.mp hi
    change i ∈ t.special
    rw [hb.summary.2.1]
    exact Finset.mem_sdiff.mpr ⟨h.inside kind hk hm.1, hm.2⟩

/-- A prescribed table stage update that clears selected types can be
realized by removing their actual bins, without changing packed items. -/
theorem Tracks.clear_exists {m : ℕ} {table next : FillUpStages.State (Fin m)}
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ}
    {unused special : Finset (Fin m)} {xs : List ℝ} {s : State m}
    (h : Tracks table s) (hr : Run initial capacity ignored initialΦ unused special xs s)
    (ht : FillUpStages.Reachable table) (kinds : Finset Kind)
    (hstep : FillUpStages.Step table next) (hactive : next.active = clearActive table.active kinds) :
    ∃ pool, Run initial capacity ignored initialΦ unused special xs ⟨s.packing, pool⟩ ∧
      FillUpStages.Reachable next ∧ Tracks next ⟨s.packing, pool⟩ ∧
      BinPool.RemovalBatch (kinds.biUnion table.active) s.pool pool := by
  have ha := h.removal_available kinds
  obtain ⟨pool, hb⟩ := BinPool.RemovalBatch.exists (kinds.biUnion table.active) s.pool ha.1 ha.2
  refine ⟨pool, hb.physical_run s.packing hr, FillUpStages.Reachable.step ht hstep, ?_, hb⟩
  apply Tracks.after_remove s.packing h hb
  exact hactive.trans (FillUpStages.clearActive_eq_remove table.active h.separate kinds)

theorem Tracks.after_promote {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    (h : Tracks table s) (b : Fin m) : Tracks table ⟨s.packing, BinPool.promote s.pool b⟩ := by
  refine ⟨h.separate, h.half, ?_⟩
  intro kind hk i hi
  exact Finset.mem_insert_of_mem (h.inside kind hk hi)

end BinStretching.PhysicalPool
