module

public import BinStretching.RuleOneHardPacking
public import BinStretching.RuleOneAdministrative
public import BinStretching.FundedPromotions
public import BinStretching.QuotaPromotions

/-! # Current quota bindings survive promotions and unrelated stage clearing -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

theorem HardCurrent.after_promotions {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} {current : Fin m} (binding : HardCurrent s kind current)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical) {pool : BinPool.State m}
    (batch : BinPool.PromotionBatch s.requested s.base.physical.pool pool) :
    HardCurrent (s.promoted pool) kind current := by
  refine ⟨binding.owned, binding.unclosed, binding.active, binding.contents, ?_⟩
  exact (batch.touched_special current (binding.touched tracked)).trans binding.phase

theorem HardCurrent.after_clear {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} {current : Fin m} (binding : HardCurrent s kind current)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    (kinds : Finset FillUpStages.Kind) (kept : kind.tableKind ∉ kinds)
    (table : FillUpStages.State (Fin m)) (active : table.active = FillUpStages.clearActive s.base.table.active kinds)
    {pool : BinPool.State m} (batch : BinPool.RemovalBatch (kinds.biUnion s.base.table.active) s.base.physical.pool pool) :
    HardCurrent (s.cleared table pool) kind current := by
  have currentActive : current ∈ s.base.table.active kind.tableKind := by rw [binding.active]; simp
  have notRemoved : current ∉ kinds.biUnion s.base.table.active := by
    intro hm
    obtain ⟨other, ho, hc⟩ := Finset.mem_biUnion.mp hm
    have he : kind.tableKind ≠ other := by intro he; exact kept (he ▸ ho)
    exact Finset.disjoint_left.mp (tracked.separate he) currentActive hc
  refine ⟨binding.owned, binding.unclosed, ?_, binding.contents, ?_⟩
  · change table.active kind.tableKind = {current}
    rw [active]
    simpa only [FillUpStages.clearActive, kept, ↓reduceIte] using binding.active
  · change current ∈ pool.special ↔ (s.layout.methods.hard kind).state.schedule.phase = .special
    rw [batch.summary.2.1]
    simpa only [Finset.mem_sdiff, notRemoved, not_false_eq_true, and_true] using binding.phase

theorem HardCurrent.after_finish_funding {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} {current : Fin m} (binding : HardCurrent s kind current) :
    HardCurrent s.finishedFunding kind current :=
  ⟨binding.owned, binding.unclosed, binding.active, binding.contents, binding.phase⟩

end BinStretching.RuleOne.Controller
