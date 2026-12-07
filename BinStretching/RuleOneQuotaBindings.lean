module

public import BinStretching.RuleOneHardPreservation

/-!
# One invariant binds every active quota-table entry to its trace

The two large-plus periods use the same physical table slot and distinct
accounting traces. The invariant records which trace owns that slot.
Every concrete operation below preserves the invariant, including a
stage change that clears a slot before another trace starts using it.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

def QuotaBindings {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : Prop :=
  ∀ slot : HardKind, ∀ current ∈ s.base.table.active slot.tableKind,
    ∃ kind : HardKind, kind.tableKind = slot.tableKind ∧ HardCurrent s kind current

section

variable {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}


theorem QuotaBindings.empty (empty : ∀ kind : HardKind, s.base.table.active kind.tableKind = ∅) :
    QuotaBindings s := by
  intro slot current active
  rw [empty slot] at active
  simp at active

theorem QuotaBindings.after_ffPacking (bindings : QuotaBindings s)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    {other : FFKind} (a : FFPacking initial capacity ignored s other) : QuotaBindings a.state := by
  intro slot current active
  obtain ⟨kind, table, binding⟩ := bindings slot current active
  exact ⟨kind, table, binding.after_ffPacking h a⟩

theorem QuotaBindings.after_mixed (bindings : QuotaBindings s)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    {other : FFKind} (a : MixedInsertion initial capacity ignored s other) : QuotaBindings a.state := by
  intro slot current active
  obtain ⟨kind, table, binding⟩ := bindings slot current active
  exact ⟨kind, table, binding.after_mixed h a⟩

theorem QuotaBindings.after_retained (bindings : QuotaBindings s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    (b : Fin m) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ s.base.physical.packing.Φ)
    (fits : initial b + (s.base.physical.packing.bins b).sum + x ≤ capacity b)
    (removed : b ∉ s.base.physical.pool.unused) :
    QuotaBindings (s.retained b x nonneg within fits) := by
  intro slot current active
  obtain ⟨kind, table, binding⟩ := bindings slot current active
  exact ⟨kind, table, binding.after_retained tracked b x nonneg within fits removed⟩

theorem QuotaBindings.after_ffOpening (bindings : QuotaBindings s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    {other : FFKind} (a : FFOpening initial capacity ignored s other) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active other.tableKind \ a.binding.active)
      (BinPool.touch s.base.physical.pool a.bin) pool) : QuotaBindings (a.state pool) := by
  intro slot current active
  have different : slot.tableKind ≠ other.tableKind := by cases slot <;> cases other <;> decide
  change current ∈ Function.update s.base.table.active other.tableKind a.binding.active slot.tableKind at active
  rw [Function.update_of_ne different] at active
  obtain ⟨kind, table, binding⟩ := bindings slot current active
  exact ⟨kind, table, binding.after_ffOpening tracked a pool batch⟩

theorem QuotaBindings.after_hardPacking (bindings : QuotaBindings s)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    {other : HardKind} (a : HardPacking initial capacity ignored s other) : QuotaBindings a.state := by
  intro slot current active
  change current ∈ s.base.table.active slot.tableKind at active
  by_cases same : slot.tableKind = other.tableKind
  · rw [same, a.binding.active, Finset.mem_singleton] at active
    subst current
    exact ⟨other, same.symm, a.maintains_current⟩
  · obtain ⟨kind, table, binding⟩ := bindings slot current active
    have different : kind ≠ other := fun he => same (table.symm.trans (congrArg HardKind.tableKind he))
    exact ⟨kind, table, binding.after_other_hardPacking h different a⟩

theorem QuotaBindings.after_hardAdvance (bindings : QuotaBindings s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    {other : HardKind} (a : HardAdvance initial capacity ignored s other) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active other.tableKind \ {a.bin})
      (BinPool.touch s.base.physical.pool a.bin) pool) : QuotaBindings (a.state pool) := by
  intro slot current active
  change current ∈ Function.update s.base.table.active other.tableKind {a.bin} slot.tableKind at active
  by_cases same : slot.tableKind = other.tableKind
  · rw [same, Function.update_self, Finset.mem_singleton] at active
    subst current
    exact ⟨other, same.symm, a.maintains_current batch⟩
  · rw [Function.update_of_ne same] at active
    obtain ⟨kind, table, binding⟩ := bindings slot current active
    exact ⟨kind, table, binding.after_other_hardAdvance tracked (by simpa only [table] using same) a pool batch⟩

theorem QuotaBindings.after_hardStart (bindings : QuotaBindings s)
    {other : HardKind} (a : HardStart initial capacity ignored s other) : QuotaBindings a.state := by
  intro slot current active
  change current ∈ Function.update s.base.table.active other.tableKind {a.bin} slot.tableKind at active
  by_cases same : slot.tableKind = other.tableKind
  · rw [same, Function.update_self, Finset.mem_singleton] at active
    subst current
    exact ⟨other, same.symm, a.maintains_current⟩
  · rw [Function.update_of_ne same] at active
    obtain ⟨kind, table, binding⟩ := bindings slot current active
    exact ⟨kind, table, binding.after_other_hardStart (by simpa only [table] using same) a⟩

theorem QuotaBindings.after_immediate (bindings : QuotaBindings s)
    (a : ImmediateOpening initial capacity ignored s) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch {a.bin} (BinPool.touch s.base.physical.pool a.bin) pool) :
    QuotaBindings (a.state pool) := by
  intro slot current active
  obtain ⟨kind, table, binding⟩ := bindings slot current active
  exact ⟨kind, table, binding.after_immediate a pool batch⟩

theorem QuotaBindings.after_promotions (bindings : QuotaBindings s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    {pool : BinPool.State m} (batch : BinPool.PromotionBatch s.requested s.base.physical.pool pool) :
    QuotaBindings (s.promoted pool) := by
  intro slot current active
  obtain ⟨kind, table, binding⟩ := bindings slot current active
  exact ⟨kind, table, binding.after_promotions tracked batch⟩

theorem QuotaBindings.after_clear (bindings : QuotaBindings s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    (kinds : Finset FillUpStages.Kind) (table : FillUpStages.State (Fin m))
    (active : table.active = FillUpStages.clearActive s.base.table.active kinds)
    {pool : BinPool.State m} (batch : BinPool.RemovalBatch (kinds.biUnion s.base.table.active) s.base.physical.pool pool) :
    QuotaBindings (s.cleared table pool) := by
  intro slot current member
  change current ∈ table.active slot.tableKind at member
  rw [active] at member
  by_cases removed : slot.tableKind ∈ kinds
  · simp [FillUpStages.clearActive, removed] at member
  · have old : current ∈ s.base.table.active slot.tableKind := by
      simpa only [FillUpStages.clearActive, removed, ↓reduceIte] using member
    obtain ⟨kind, same, binding⟩ := bindings slot current old
    exact ⟨kind, same, binding.after_clear tracked kinds (by simpa only [same] using removed) table active batch⟩

theorem QuotaBindings.after_finish_funding (bindings : QuotaBindings s) : QuotaBindings s.finishedFunding := by
  intro slot current active
  obtain ⟨kind, table, binding⟩ := bindings slot current active
  exact ⟨kind, table, binding.after_finish_funding⟩

end
end BinStretching.RuleOne.Controller
