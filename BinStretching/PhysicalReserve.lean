module

public import BinStretching.PhysicalPromotions

/-!
# Rule 3 can execute its requested ordered promotions

The numeric promotion reserve is connected to the real pool's counts,
the initial ceiling-sized special set, and the tracked bound of eight
half-full bins. No candidate-count or batch-existence assumption is used.
-/

@[expose] public section

namespace BinStretching.PhysicalPool

theorem candidates_eq_exclude_half {m : ℕ} (s : State m) :
    BinPool.candidates s.pool = (s.pool.unused \ s.pool.special) \ halfFull s := by
  ext i
  simp only [BinPool.candidates, halfFull, Finset.mem_sdiff, Finset.mem_inter]
  tauto

end BinStretching.PhysicalPool
