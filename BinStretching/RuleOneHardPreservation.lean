module

public import BinStretching.RuleOneRolePreservation

/-!
# Current quota bins survive the other packing methods

Disjoint ownership prevents another method from changing the current
bin's contents. Active-table separation prevents another method's
retirement batch from removing it. These are execution invariants,
not extra noninterference assumptions on individual input items.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

theorem HardCurrent.transport {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s t : State m ε ignored} {kind : HardKind} {current : Fin m}
    (binding : HardCurrent s kind current)
    (method : t.layout.methods.hard kind = s.layout.methods.hard kind)
    (owned : t.layout.owned (.inr (.inl kind)) = s.layout.owned (.inr (.inl kind)))
    (closed : t.layout.closed (.inr (.inl kind)) = s.layout.closed (.inr (.inl kind)))
    (active : t.base.table.active kind.tableKind = s.base.table.active kind.tableKind)
    (contents : t.base.physical.packing.bins current = s.base.physical.packing.bins current)
    (special : current ∈ t.base.physical.pool.special ↔ current ∈ s.base.physical.pool.special) :
    HardCurrent t kind current := by
  refine ⟨?_, ?_, active.trans binding.active, ?_, ?_⟩
  · change current ∈ t.layout.owned (.inr (.inl kind))
    rw [owned]
    exact binding.owned
  · change current ∉ t.layout.closed (.inr (.inl kind))
    rw [closed]
    exact binding.unclosed
  · rw [contents, method]
    exact binding.contents
  · rw [method]
    exact special.trans binding.phase

theorem HardCurrent.ne_fresh {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} {current b : Fin m}
    (binding : HardCurrent s kind current) (fresh : b ∉ s.layout.hardOwned kind) : current ≠ b :=
  fun he => fresh (he ▸ binding.owned)

theorem HardCurrent.unused {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} {current : Fin m}
    (binding : HardCurrent s kind current) (tracked : PhysicalPool.Tracks s.base.table s.base.physical) :
    current ∈ s.base.physical.pool.unused := by
  have active : current ∈ FillUpStages.activeBins s.base.table.active :=
    Finset.mem_biUnion.mpr ⟨kind.tableKind, Finset.mem_univ _, by rw [binding.active]; simp⟩
  rw [tracked.half] at active
  exact (Finset.mem_inter.mp active).1

theorem HardCurrent.after_ffPacking {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    {kind : HardKind} {current : Fin m} (binding : HardCurrent s kind current)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    {other : FFKind} (a : FFPacking initial capacity ignored s other) : HardCurrent a.state kind current := by
  have owned : (s.layout.ffBinding other).address ⟨a.j.val, a.opened⟩ ∈ s.layout.owned (.inl other) :=
    Finset.mem_map.mpr ⟨⟨a.j.val, a.opened⟩, Finset.mem_univ _, rfl⟩
  have ne := binding.ne_fresh (h.fresh_for_other (second := .inr (.inl kind)) (by simp) _ owned)
  apply binding.transport (t := a.state) rfl rfl rfl rfl _ Iff.rfl
  exact Function.update_of_ne ne _ _

theorem HardCurrent.after_mixed {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    {kind : HardKind} {current : Fin m} (binding : HardCurrent s kind current)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    {other : FFKind} (a : MixedInsertion initial capacity ignored s other) : HardCurrent a.state kind current := by
  have owned : a.bin ∈ s.layout.owned (.inl other) :=
    Finset.mem_map.mpr ⟨⟨a.j.val, by have := a.closed; omega⟩, Finset.mem_univ _, rfl⟩
  have ne := binding.ne_fresh (h.fresh_for_other (second := .inr (.inl kind)) (by simp) _ owned)
  apply binding.transport (t := a.state) rfl rfl rfl rfl _ Iff.rfl
  exact Function.update_of_ne ne _ _

theorem HardCurrent.after_retained {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} {current : Fin m} (binding : HardCurrent s kind current)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    (b : Fin m) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ s.base.physical.packing.Φ)
    (fits : initial b + (s.base.physical.packing.bins b).sum + x ≤ capacity b)
    (removed : b ∉ s.base.physical.pool.unused) :
    HardCurrent (s.retained b x nonneg within fits) kind current := by
  have ne : current ≠ b := fun he => removed (he ▸ binding.unused tracked)
  apply binding.transport (t := s.retained b x nonneg within fits) rfl rfl rfl rfl _ Iff.rfl
  exact Function.update_of_ne ne _ _

theorem HardCurrent.after_ffOpening {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} {current : Fin m} (binding : HardCurrent s kind current)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    {other : FFKind} (a : FFOpening initial capacity ignored s other) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active other.tableKind \ a.binding.active)
      (BinPool.touch s.base.physical.pool a.bin) pool) : HardCurrent (a.state pool) kind current := by
  have different : other.tableKind ≠ kind.tableKind := by cases other <;> cases kind <;> decide
  have ne := binding.ne_fresh (a.fresh (.inr (.inl kind)))
  have notRemoved : current ∉ s.base.table.active other.tableKind \ a.binding.active := by
    intro hc
    exact Finset.disjoint_left.mp (tracked.separate different) (Finset.mem_sdiff.mp hc).1
      (by rw [binding.active]; simp)
  apply binding.transport (t := a.state pool) rfl rfl rfl
  · exact Function.update_of_ne (Ne.symm different) _ _
  · exact Function.update_of_ne ne _ _
  · change current ∈ pool.special ↔ current ∈ s.base.physical.pool.special
    rw [batch.summary.2.1]
    simp only [BinPool.touch, Finset.mem_sdiff, notRemoved, not_false_eq_true, and_true]

theorem HardCurrent.after_other_hardPacking {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    {kind other : HardKind} {current : Fin m} (binding : HardCurrent s kind current)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (different : kind ≠ other) (a : HardPacking initial capacity ignored s other) :
    HardCurrent a.state kind current := by
  have fresh := h.fresh_for_other (first := .inr (.inl other)) (second := .inr (.inl kind))
    (by intro he; exact different (Sum.inl.inj (Sum.inr.inj he)).symm) a.current a.binding.owned
  have ne := binding.ne_fresh fresh
  apply binding.transport
  · simp [HardPacking.state, HardPacking.layout, Layout.withHard, Methods.withHard, different, Layout.after_steps]
  · cases other <;> cases kind <;> first | exact False.elim (different rfl) | rfl
  · cases other <;> cases kind <;> first | exact False.elim (different rfl) | rfl
  · rfl
  · exact Function.update_of_ne ne _ _
  · rfl

theorem HardCurrent.after_other_hardAdvance {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind other : HardKind} {current : Fin m}
    (binding : HardCurrent s kind current) (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    (different : kind.tableKind ≠ other.tableKind) (a : HardAdvance initial capacity ignored s other)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active other.tableKind \ {a.bin})
      (BinPool.touch s.base.physical.pool a.bin) pool) : HardCurrent (a.state pool) kind current := by
  have kinds : kind ≠ other := fun he => different (congrArg HardKind.tableKind he)
  have ne := binding.ne_fresh (a.fresh (.inr (.inl kind)))
  have notRemoved : current ∉ s.base.table.active other.tableKind \ {a.bin} := by
    intro hc
    exact Finset.disjoint_left.mp (tracked.separate different.symm) (Finset.mem_sdiff.mp hc).1
      (by rw [binding.active]; simp)
  apply binding.transport
  · simp [HardAdvance.state, HardAdvance.layout, Layout.withHard, Methods.withHard, kinds, Layout.after_steps]
  · cases other <;> cases kind <;> first | exact False.elim (kinds rfl) | rfl
  · cases other <;> cases kind <;> first | exact False.elim (kinds rfl) | rfl
  · exact Function.update_of_ne different _ _
  · exact Function.update_of_ne ne _ _
  · change current ∈ pool.special ↔ current ∈ s.base.physical.pool.special
    rw [batch.summary.2.1]
    simp only [BinPool.touch, Finset.mem_sdiff, notRemoved, not_false_eq_true, and_true]

theorem HardCurrent.after_other_hardStart {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind other : HardKind} {current : Fin m}
    (binding : HardCurrent s kind current) (different : kind.tableKind ≠ other.tableKind)
    (a : HardStart initial capacity ignored s other) : HardCurrent a.state kind current := by
  have kinds : kind ≠ other := fun he => different (congrArg HardKind.tableKind he)
  have ne := binding.ne_fresh (a.fresh (.inr (.inl kind)))
  apply binding.transport
  · simp [HardStart.state, HardStart.layout, Layout.withHard, Methods.withHard, kinds, Layout.after_steps]
  · cases other <;> cases kind <;> first | exact False.elim (kinds rfl) | rfl
  · cases other <;> cases kind <;> first | exact False.elim (kinds rfl) | rfl
  · exact Function.update_of_ne different _ _
  · exact Function.update_of_ne ne _ _
  · rfl

theorem HardCurrent.after_immediate {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} {current : Fin m}
    (binding : HardCurrent s kind current) (a : ImmediateOpening initial capacity ignored s)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch {a.bin} (BinPool.touch s.base.physical.pool a.bin) pool) :
    HardCurrent (a.state pool) kind current := by
  have ne := binding.ne_fresh (a.fresh (.inr (.inl kind)))
  apply binding.transport (t := a.state pool) rfl rfl rfl rfl
  · exact Function.update_of_ne ne _ _
  · change current ∈ pool.special ↔ current ∈ s.base.physical.pool.special
    rw [batch.summary.2.1]
    simp only [BinPool.touch, Finset.mem_sdiff, Finset.mem_singleton, ne, not_false_eq_true, and_true]

end BinStretching.RuleOne.Controller
