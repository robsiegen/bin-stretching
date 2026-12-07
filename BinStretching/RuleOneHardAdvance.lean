module

public import BinStretching.RuleOneHardPacking

/-! # Completing a quota bin and opening its prescribed successor -/

@[expose] public section

namespace BinStretching.RuleOne

def resizeAddress {m n n' : ℕ} (h : n = n') (address : Fin n' ↪ Fin m) : Fin n ↪ Fin m where
  toFun i := address ⟨i.val, by have := i.isLt; omega⟩
  inj' := by
    intro i j he
    exact Fin.ext (congrArg (fun k : Fin n' => k.val) (address.injective he))

theorem resizeAddress_image {m n n' : ℕ} (h : n = n') (address : Fin n' ↪ Fin m) :
    Finset.univ.map (resizeAddress h address) = Finset.univ.map address := by
  subst n'
  rfl

namespace Controller

theorem schedule_step_count {ρ : ℝ} {s t : GroupSchedule.State} (h : GroupSchedule.Step ρ s t) :
    t.special + t.outside = s.special + s.outside + 1 := by
  cases h <;> dsimp <;> omega

structure HardAdvance {m : ℕ} {ε : ℝ} (initial capacity ignored : Fin m → ℝ)
    (s : State m ε ignored) (kind : HardKind) where
  current : Fin m
  binding : HardCurrent s kind current
  next : GroupSchedule.State
  order : GroupSchedule.Step (kind.ratio ε (s.layout.methods.hard kind).β) (s.layout.methods.hard kind).state.schedule next
  full : (s.layout.methods.hard kind).state.active.length = kind.quota (s.layout.methods.hard kind).state.schedule.phase
  bin : Fin m
  unused : bin ∈ s.base.physical.pool.unused
  untouched : bin ∉ s.base.physical.pool.touched
  fresh : ∀ k, bin ∉ s.layout.owned k
  empty : s.base.physical.packing.bins bin = []
  choice : bin ∈ s.base.physical.pool.special ↔ next.phase = .special
  enabled : 1 ≤ FillUpStages.activeQuota s.base.table.stage kind.tableKind
  x : ℝ
  lower : kind.lower ε (s.layout.methods.hard kind).β ≤ x
  nonneg : 0 ≤ x
  within : x ≤ s.base.physical.packing.Φ
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  size : x ≤ upper
  capacityQuota : initial bin + (kind.quota next.phase : ℝ) * upper ≤ capacity bin

def HardAdvance.method {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind) : HardMethod ε kind :=
  (s.layout.methods.hard kind).advance a.next a.order a.full a.x a.lower a.nonneg

theorem HardAdvance.removed {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind) :
    a.method.removed = (s.layout.methods.hard kind).removed + 1 := by
  exact schedule_step_count a.order

def HardAdvance.closed {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind) :
    Fin a.method.removed ↪ Fin m :=
  resizeAddress a.removed (appendAddress (s.layout.hardClosed kind) a.current a.binding.unclosed)

theorem HardAdvance.closed_image {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind) :
    Finset.univ.map a.closed = insert a.current (Finset.univ.map (s.layout.hardClosed kind)) := by
  rw [HardAdvance.closed, resizeAddress_image, appendAddress_image]

theorem HardAdvance.closed_owned {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind) (i : Fin a.method.removed) :
    a.closed i ∈ insert a.bin (s.layout.hardOwned kind) := by
  have hm : a.closed i ∈ Finset.univ.map a.closed := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [a.closed_image] at hm
  rcases Finset.mem_insert.mp hm with he | old
  · rw [he]
    exact Finset.mem_insert_of_mem a.binding.owned
  · obtain ⟨j, _, he⟩ := Finset.mem_map.mp old
    rw [← he]
    exact Finset.mem_insert_of_mem (s.layout.hardClosed_owned kind j)

theorem HardAdvance.fits {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind) :
    initial a.bin + (s.base.physical.packing.bins a.bin).sum + a.x ≤ capacity a.bin := by
  have hq : (1 : ℝ) ≤ (kind.quota a.next.phase : ℝ) := by exact_mod_cast kind.quota_pos a.next.phase
  rw [a.empty, List.sum_nil]
  nlinarith [a.capacityQuota, a.upper_nonneg, a.size]

noncomputable def HardAdvance.itemBinding {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind) :
    ItemBinding a.method.items (insert a.bin (s.layout.hardOwned kind))
      (CreditedPacking.put s.base.physical.packing a.bin a.x) :=
  (s.layout.hardBinding kind).after_open a.bin (a.fresh (.inr (.inl kind))) a.x

noncomputable def HardAdvance.layout {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind) :
    Layout ε ignored (CreditedPacking.put s.base.physical.packing a.bin a.x) :=
  (s.layout.after_steps (CreditedPacking.Steps.pack (CreditedPacking.Steps.refl _) a.bin a.x
    a.nonneg a.within a.fits)).withHard kind a.method (insert a.bin (s.layout.hardOwned kind))
      a.itemBinding a.closed a.closed_owned

noncomputable def HardAdvance.state {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind)
    (pool : BinPool.State m) : State m ε ignored :=
  ⟨FillUpExecution.packed s.base a.bin a.x pool
    {s.base.table with active := Function.update s.base.table.active kind.tableKind {a.bin}}, s.funding, a.layout⟩

theorem HardAdvance.step {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ {a.bin})
      (BinPool.touch s.base.physical.pool a.bin) pool) :
    Step initial capacity ignored ε s [a.x] (a.state pool) := by
  refine ⟨Move.execute (FillUpExecution.Step.openBin s.base kind.tableKind a.bin a.x a.nonneg a.within a.fits
    a.unused a.untouched {a.bin} (by simp) (by simp) (by simpa using a.enabled)
    (fun hn => False.elim (hn kind.outside)) pool batch),
    Evolution.hardAdvance s.layout.methods kind a.next a.order a.full a.x a.lower a.nonneg,
    FundingMove.idle _, Allocation.openBin (.inr (.inl kind)) a.bin a.fresh ?_ ?_, ?_, ?_, rfl, rfl⟩
  · change a.layout.owned (.inr (.inl kind)) ⊆ insert a.bin (s.layout.hardOwned kind)
    simp [HardAdvance.layout]
  · intro k hk
    change a.layout.owned k ⊆ _
    simp [HardAdvance.layout, hk]
  · intro k
    change s.layout.closed k ⊆ a.layout.closed k
    simp only [HardAdvance.layout, Layout.withHard_closed, Layout.after_steps_closed]
    split_ifs with hk
    · subst k
      rw [a.closed_image]
      exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  · change pool.closedSpecial ∪ pool.closedOutside ⊆ _
    rw [batch_histories batch]
    apply Finset.union_subset
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · intro b hb
      have he : b = a.current := by
        have hm := (Finset.mem_sdiff.mp hb).1
        rw [a.binding.active] at hm
        exact Finset.mem_singleton.mp hm
      subst b
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨.inr (.inl kind), Finset.mem_univ _, ?_⟩
      change a.current ∈ a.layout.closed (.inr (.inl kind))
      simp [HardAdvance.layout, a.closed_image]

theorem HardAdvance.maintains_current {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind)
    {pool : BinPool.State m}
    (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ {a.bin})
      (BinPool.touch s.base.physical.pool a.bin) pool) : HardCurrent (a.state pool) kind a.bin := by
  have different : a.bin ≠ a.current := by
    intro he
    exact a.fresh (.inr (.inl kind)) (he ▸ a.binding.owned)
  have freshClosed : a.bin ∉ Finset.univ.map (s.layout.hardClosed kind) := by
    intro hi
    obtain ⟨i, _, he⟩ := Finset.mem_map.mp hi
    exact a.fresh (.inr (.inl kind)) (he ▸ s.layout.hardClosed_owned kind i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change a.bin ∈ a.layout.owned (.inr (.inl kind))
    simp [HardAdvance.layout]
  · change a.bin ∉ a.layout.closed (.inr (.inl kind))
    simp [HardAdvance.layout, a.closed_image, different, freshClosed]
  · simp [HardAdvance.state, FillUpExecution.packed]
  · cases kind <;> simp [HardAdvance.state, FillUpExecution.packed, CreditedPacking.put, a.empty,
      HardAdvance.layout, Layout.withHard, Methods.withHard, HardAdvance.method, HardMethod.advance, Function.update]
  · change a.bin ∈ pool.special ↔ (a.layout.methods.hard kind).state.schedule.phase = .special
    have he : (a.layout.methods.hard kind).state.schedule.phase = a.next.phase := by
      cases kind <;> rfl
    rw [he, batch.summary.2.1]
    change a.bin ∈ s.base.physical.pool.special \ (s.base.table.active kind.tableKind \ {a.bin}) ↔ _
    simpa using a.choice

end Controller
end BinStretching.RuleOne
