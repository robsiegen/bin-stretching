module

public import BinStretching.PhysicalPool
public import BinStretching.PoolRemovals

/-! # Realizing removal batches without changing physical contents -/

@[expose] public section

namespace BinStretching

theorem BinPool.RemovalBatch.physical_run {m : ℕ} {removed : Finset (Fin m)}
    {s t : BinPool.State m} (h : BinPool.RemovalBatch removed s t)
    (packing : CreditedPacking.State m)
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ}
    {unused special : Finset (Fin m)} {xs : List ℝ}
    (hr : PhysicalPool.Run initial capacity ignored initialΦ unused special xs ⟨packing, s⟩) :
    PhysicalPool.Run initial capacity ignored initialΦ unused special xs ⟨packing, t⟩ := by
  induction h with
  | nil => exact hr
  | cons b fresh unused touched rest ih =>
    apply ih
    exact PhysicalPool.Run.step hr (PhysicalPool.Step.administrative _ _
      (BinPool.close_step _ b unused touched) (BinPool.close_touched _ b))

theorem halfFull_after_removal {m : ℕ} {removed : Finset (Fin m)}
    {s t : BinPool.State m} (h : BinPool.RemovalBatch removed s t)
    (packing : CreditedPacking.State m) :
    PhysicalPool.halfFull ⟨packing, t⟩ = PhysicalPool.halfFull ⟨packing, s⟩ \ removed := by
  have hs := h.summary
  change t.unused ∩ t.touched = (s.unused ∩ s.touched) \ removed
  rw [hs.1, hs.2.2]
  ext i
  simp [and_assoc, and_comm]

theorem BinPool.RemovalBatch.physical_steps {m : ℕ} {removed : Finset (Fin m)}
    {s t : BinPool.State m} (h : BinPool.RemovalBatch removed s t)
    (packing : CreditedPacking.State m) (initial capacity : Fin m → ℝ) :
    PhysicalPool.Steps initial capacity ⟨packing, s⟩ ⟨packing, t⟩ := by
  induction h with
  | nil => exact PhysicalPool.Steps.refl _
  | cons b fresh unused touched rest ih =>
    exact (PhysicalPool.Steps.next (PhysicalPool.Steps.refl _)
      (PhysicalPool.Step.administrative _ _ (BinPool.close_step _ b unused touched)
        (BinPool.close_touched _ b))).trans ih

end BinStretching
