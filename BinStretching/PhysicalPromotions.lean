module

public import BinStretching.TrackedBins
public import BinStretching.OrderedPromotions
public import BinStretching.PromotionCounter

/-! # Ordered physical promotions and the exact floor update -/

@[expose] public section

namespace BinStretching

theorem BinPool.PromotionBatch.physical_run {m : ℕ} {n : ℕ}
    {s t : BinPool.State m} (h : BinPool.PromotionBatch n s t)
    (packing : CreditedPacking.State m)
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ}
    {unused special : Finset (Fin m)} {xs : List ℝ}
    (hr : PhysicalPool.Run initial capacity ignored initialΦ unused special xs ⟨packing, s⟩) :
    PhysicalPool.Run initial capacity ignored initialΦ unused special xs ⟨packing, t⟩ := by
  induction h with
  | zero => exact hr
  | next b hb first rest ih =>
    exact ih (PhysicalPool.Run.step hr (PhysicalPool.Step.administrative _ _
      (BinPool.Step.promote _ b hb first) rfl))

theorem BinPool.PromotionBatch.physical_steps {m : ℕ} {n : ℕ}
    {s t : BinPool.State m} (h : BinPool.PromotionBatch n s t)
    (packing : CreditedPacking.State m) (initial capacity : Fin m → ℝ) :
    PhysicalPool.Steps initial capacity ⟨packing, s⟩ ⟨packing, t⟩ := by
  induction h with
  | zero => exact PhysicalPool.Steps.refl _
  | next b hb first rest ih =>
    exact (PhysicalPool.Steps.next (PhysicalPool.Steps.refl _)
      (PhysicalPool.Step.administrative _ _ (BinPool.Step.promote _ b hb first) rfl)).trans ih

namespace PhysicalPool

theorem Tracks.after_promotionBatch {m : ℕ} {table : FillUpStages.State (Fin m)}
    (packing : CreditedPacking.State m) {s t : BinPool.State m} {n : ℕ}
    (batch : BinPool.PromotionBatch n s t) (h : Tracks table ⟨packing, s⟩) :
    Tracks table ⟨packing, t⟩ := by
  induction batch with
  | zero => exact h
  | next b hb first rest ih => exact ih (h.after_promote b)

noncomputable def score {m : ℕ} (ε : ℝ) (s : State m) : ℝ :=
  s.packing.V / (10 + 6 * ε) - (s.pool.removedOutside : ℝ)

noncomputable def requestedPromotions {m : ℕ} (ε : ℝ) (s : State m) : ℕ :=
  (⌊score ε s⌋ - (s.pool.promotions : ℤ)).toNat

theorem requestedPromotions_update {m : ℕ} (ε : ℝ) (s : State m) :
    (s.pool.promotions : ℤ) + (requestedPromotions ε s : ℤ) =
      max (s.pool.promotions : ℤ) ⌊score ε s⌋ := by
  unfold requestedPromotions
  omega

theorem requestedPromotions_positive {m : ℕ} (ε : ℝ) (s : State m)
    (h : 0 < requestedPromotions ε s) :
    (s.pool.promotions : ℤ) + (requestedPromotions ε s : ℤ) = ⌊score ε s⌋ := by
  unfold requestedPromotions at *
  omega

theorem promotionBatch_history {m : ℕ} {s : State m} {pool : BinPool.State m}
    (ε : ℝ) (history : List ℝ) (hp : (s.pool.promotions : ℤ) = promotionCount history)
    (batch : BinPool.PromotionBatch (requestedPromotions ε s) s.pool pool) :
    (pool.promotions : ℤ) = promotionCount (score ε s :: history) := by
  rw [batch.summary.2.2.2.2.1, Nat.cast_add, requestedPromotions_update, hp]
  rfl

end PhysicalPool
end BinStretching
