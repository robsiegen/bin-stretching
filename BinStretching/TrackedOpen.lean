module

public import BinStretching.TrackedBins

/-! # Opening a physical bin and updating its type's active entries -/

@[expose] public section

namespace BinStretching.PhysicalPool

open FillUpStages (Kind activeBins outsideKinds)

theorem halfFull_after_pack {m : ℕ} (s : State m) (b : Fin m) (x : ℝ)
    (hb : b ∈ s.pool.unused) :
    halfFull ⟨CreditedPacking.put s.packing b x, BinPool.touch s.pool b⟩ = insert b (halfFull s) := by
  change s.pool.unused ∩ insert b s.pool.touched = insert b (s.pool.unused ∩ s.pool.touched)
  ext i
  by_cases he : i = b
  · subst i
    simp [hb]
  · simp [he]

theorem Tracks.after_open {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    (h : Tracks table s) (kind : Kind) (b : Fin m) (x : ℝ) (next : Finset (Fin m))
    (unused : b ∈ s.pool.unused) (fresh : b ∉ s.pool.touched)
    (contains : b ∈ next) (kept : next ⊆ insert b (table.active kind))
    (inside : kind ∉ outsideKinds → b ∈ s.pool.special)
    {pool : BinPool.State m}
    (batch : BinPool.RemovalBatch (table.active kind \ next) (BinPool.touch s.pool b) pool) :
    Tracks { table with active := Function.update table.active kind next }
      ⟨CreditedPacking.put s.packing b x, pool⟩ := by
  have hnew : b ∉ activeBins table.active := by
    rw [h.half]
    exact fun hb => fresh (Finset.mem_inter.mp hb).2
  have hnot : b ∉ table.active kind \ next := fun hb => (Finset.mem_sdiff.mp hb).2 contains
  refine ⟨FillUpStages.replace_separate table.active h.separate kind b hnew next kept, ?_, ?_⟩
  · change activeBins (Function.update table.active kind next) =
      halfFull ⟨CreditedPacking.put s.packing b x, pool⟩
    rw [FillUpStages.replace_activeBins table.active h.separate kind b next contains kept,
      halfFull_after_removal batch, halfFull_after_pack s b x unused, h.half]
    ext i
    by_cases he : i = b
    · subst i
      simp [hnot]
    · simp [he]
  · intro k hk i hi
    change i ∈ Function.update table.active kind next k at hi
    change i ∈ pool.special
    rw [batch.summary.2.1]
    change i ∈ s.pool.special \ (table.active kind \ next)
    by_cases he : k = kind
    · subst k
      rw [Function.update_self] at hi
      refine Finset.mem_sdiff.mpr ⟨?_, fun hm => (Finset.mem_sdiff.mp hm).2 hi⟩
      rcases Finset.mem_insert.mp (kept hi) with rfl | hi
      · exact inside hk
      · exact h.inside kind hk hi
    · rw [Function.update_of_ne he] at hi
      refine Finset.mem_sdiff.mpr ⟨h.inside k hk hi, ?_⟩
      intro hm
      exact Finset.disjoint_left.mp (h.separate he) hi (Finset.mem_sdiff.mp hm).1

/-- The opening operation and all required old-bin removals exist as a
physical execution. Its table remains reachable and accurately records
the physical half-full bins; global half-full bounds are consequences. -/
theorem Tracks.open_exists {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ}
    {unused special : Finset (Fin m)} {xs : List ℝ}
    (h : Tracks table s) (hr : Run initial capacity ignored initialΦ unused special xs s)
    (ht : FillUpStages.Reachable table) (kind : Kind) (b : Fin m) (x : ℝ)
    (hx : 0 ≤ x) (within : x ≤ s.packing.Φ)
    (fits : initial b + (s.packing.bins b).sum + x ≤ capacity b)
    (hbu : b ∈ s.pool.unused) (fresh : b ∉ s.pool.touched)
    (next : Finset (Fin m)) (contains : b ∈ next) (kept : next ⊆ insert b (table.active kind))
    (quota : next.card ≤ FillUpStages.activeQuota table.stage kind)
    (inside : kind ∉ outsideKinds → b ∈ s.pool.special) :
    ∃ pool, Run initial capacity ignored initialΦ unused special (x :: xs)
        ⟨CreditedPacking.put s.packing b x, pool⟩ ∧
      FillUpStages.Reachable { table with active := Function.update table.active kind next } ∧
      Tracks { table with active := Function.update table.active kind next }
        ⟨CreditedPacking.put s.packing b x, pool⟩ ∧
      BinPool.RemovalBatch (table.active kind \ next) (BinPool.touch s.pool b) pool := by
  have hold : table.active kind ⊆ halfFull s := by
    intro i hi
    rw [← h.half]
    exact Finset.mem_biUnion.mpr ⟨kind, Finset.mem_univ _, hi⟩
  have hu : table.active kind \ next ⊆ (BinPool.touch s.pool b).unused := by
    intro i hi
    exact (Finset.mem_inter.mp (hold (Finset.mem_sdiff.mp hi).1)).1
  have htouch : table.active kind \ next ⊆ (BinPool.touch s.pool b).touched := by
    intro i hi
    exact Finset.mem_insert_of_mem (Finset.mem_inter.mp (hold (Finset.mem_sdiff.mp hi).1)).2
  obtain ⟨pool, hb⟩ := BinPool.RemovalBatch.exists (table.active kind \ next) (BinPool.touch s.pool b) hu htouch
  have hpacked : Run initial capacity ignored initialΦ unused special (x :: xs)
      ⟨CreditedPacking.put s.packing b x, BinPool.touch s.pool b⟩ :=
    Run.step hr (Step.pack s b x hx within fits)
  exact ⟨pool, hb.physical_run _ hpacked,
    FillUpStages.Reachable.step ht (FillUpStages.Step.openBin table kind b next contains kept quota),
    h.after_open kind b x next hbu fresh contains kept inside hb, hb⟩

end BinStretching.PhysicalPool
