module

public import BinStretching.TrackedOpen

/-! # Packing into existing bins and immediately removing a fresh bin -/

@[expose] public section

namespace BinStretching.PhysicalPool

theorem Tracks.after_existing {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    (h : Tracks table s) (b : Fin m) (x : ℝ)
    (existing : b ∈ s.pool.touched ∨ b ∉ s.pool.unused) :
    Tracks table ⟨CreditedPacking.put s.packing b x, BinPool.touch s.pool b⟩ := by
  refine ⟨h.separate, ?_, h.inside⟩
  rw [h.half]
  change s.pool.unused ∩ s.pool.touched = s.pool.unused ∩ insert b s.pool.touched
  ext i
  by_cases he : i = b
  · subst i
    rcases existing with he | he <;> simp [he]
  · simp [he]

theorem Tracks.after_immediate {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    (h : Tracks table s) (b : Fin m) (x : ℝ)
    (unused : b ∈ s.pool.unused) (fresh : b ∉ s.pool.touched)
    {pool : BinPool.State m} (batch : BinPool.RemovalBatch {b} (BinPool.touch s.pool b) pool) :
    Tracks table ⟨CreditedPacking.put s.packing b x, pool⟩ := by
  have hnot : b ∉ halfFull s := fun hb => fresh (Finset.mem_inter.mp hb).2
  refine ⟨h.separate, ?_, ?_⟩
  · rw [halfFull_after_removal batch, halfFull_after_pack s b x unused, h.half]
    ext i
    by_cases he : i = b
    · subst i
      simp [hnot]
    · simp [he]
  · intro kind hk i hi
    change i ∈ pool.special
    rw [batch.summary.2.1]
    refine Finset.mem_sdiff.mpr ⟨h.inside kind hk hi, ?_⟩
    intro he
    have hie : i = b := Finset.mem_singleton.mp he
    subst i
    exact hnot (h.half ▸ Finset.mem_biUnion.mpr ⟨kind, Finset.mem_univ _, hi⟩)

end BinStretching.PhysicalPool
