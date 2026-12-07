module

public import BinStretching.PhysicalQuota
public import BinStretching.CertifiedExecution
public import BinStretching.ExecutionBudget

/-! # Promotions leave the current quota bin's classification unchanged -/

@[expose] public section

namespace BinStretching

theorem BinPool.PromotionBatch.touched_special {m : ℕ} {n : ℕ} {s t : BinPool.State m}
    (batch : BinPool.PromotionBatch n s t) (i : Fin m) (ht : i ∈ s.touched) :
    i ∈ t.special ↔ i ∈ s.special := by
  induction batch with
  | zero => rfl
  | @next n s t b hb first rest ih =>
    have he : i ≠ b := by
      intro he
      subst i
      exact (Finset.mem_sdiff.mp hb).2 ht
    have ih' := ih ht
    simpa only [BinPool.promote, Finset.mem_insert, he, false_or] using ih'

namespace FillUpExecution

end FillUpExecution
end BinStretching
