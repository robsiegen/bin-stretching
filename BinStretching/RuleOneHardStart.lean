module

public import BinStretching.RuleOneHardPacking

/-! # Starting a quota trace in a fresh special bin -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

structure HardStart {m : ℕ} {ε : ℝ} (initial capacity ignored : Fin m → ℝ)
    (s : State m ε ignored) (kind : HardKind) where
  active_empty : (s.layout.methods.hard kind).state.active = []
  phase : (s.layout.methods.hard kind).state.schedule.phase = .special
  table_empty : s.base.table.active kind.tableKind = ∅
  bin : Fin m
  unused : bin ∈ s.base.physical.pool.unused
  untouched : bin ∉ s.base.physical.pool.touched
  fresh : ∀ k, bin ∉ s.layout.owned k
  empty : s.base.physical.packing.bins bin = []
  special : bin ∈ s.base.physical.pool.special
  enabled : 1 ≤ FillUpStages.activeQuota s.base.table.stage kind.tableKind
  x : ℝ
  lower : kind.lower ε (s.layout.methods.hard kind).β ≤ x
  nonneg : 0 ≤ x
  within : x ≤ s.base.physical.packing.Φ
  fits : initial bin + (s.base.physical.packing.bins bin).sum + x ≤ capacity bin

theorem HardStart.room {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardStart initial capacity ignored s kind) :
    (s.layout.methods.hard kind).state.active.length < kind.quota (s.layout.methods.hard kind).state.schedule.phase := by
  rw [a.active_empty, List.length_nil]
  exact kind.quota_pos _

def HardStart.method {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardStart initial capacity ignored s kind) : HardMethod ε kind :=
  (s.layout.methods.hard kind).pack a.x a.lower a.nonneg a.room

noncomputable def HardStart.itemBinding {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardStart initial capacity ignored s kind) :
    ItemBinding a.method.items (insert a.bin (s.layout.hardOwned kind))
      (CreditedPacking.put s.base.physical.packing a.bin a.x) :=
  (s.layout.hardBinding kind).after_open a.bin (a.fresh (.inr (.inl kind))) a.x

def HardStart.closed {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardStart initial capacity ignored s kind) :
    Fin a.method.removed ↪ Fin m := s.layout.hardClosed kind

theorem HardStart.closed_owned {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardStart initial capacity ignored s kind) (i : Fin a.method.removed) :
    a.closed i ∈ insert a.bin (s.layout.hardOwned kind) :=
  Finset.mem_insert_of_mem (s.layout.hardClosed_owned kind i)

noncomputable def HardStart.layout {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardStart initial capacity ignored s kind) :
    Layout ε ignored (CreditedPacking.put s.base.physical.packing a.bin a.x) :=
  (s.layout.after_steps (CreditedPacking.Steps.pack (CreditedPacking.Steps.refl _) a.bin a.x
    a.nonneg a.within a.fits)).withHard kind a.method (insert a.bin (s.layout.hardOwned kind))
      a.itemBinding a.closed a.closed_owned

noncomputable def HardStart.state {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardStart initial capacity ignored s kind) : State m ε ignored :=
  ⟨FillUpExecution.packed s.base a.bin a.x (BinPool.touch s.base.physical.pool a.bin)
    {s.base.table with active := Function.update s.base.table.active kind.tableKind {a.bin}}, s.funding, a.layout⟩

theorem HardStart.step {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardStart initial capacity ignored s kind) :
    Step initial capacity ignored ε s [a.x] a.state := by
  refine ⟨Move.execute (FillUpExecution.Step.openBin s.base kind.tableKind a.bin a.x a.nonneg a.within a.fits
    a.unused a.untouched {a.bin} (by simp) (by simp) (by simpa using a.enabled)
    (fun _ => a.special) _ (by rw [a.table_empty]; simpa using BinPool.RemovalBatch.nil _)),
    Evolution.hardPack s.layout.methods kind a.x a.lower a.nonneg a.room, FundingMove.idle _,
    Allocation.openBin (.inr (.inl kind)) a.bin a.fresh ?_ ?_, ?_,
    Finset.subset_union_left.trans Finset.subset_union_left, rfl, rfl⟩
  · change a.layout.owned (.inr (.inl kind)) ⊆ insert a.bin (s.layout.hardOwned kind)
    simp [HardStart.layout]
  · intro k hk
    change a.layout.owned k ⊆ _
    simp [HardStart.layout, hk]
  · intro k
    change s.layout.closed k ⊆ a.layout.closed k
    simp only [HardStart.layout, Layout.withHard_closed, Layout.after_steps_closed]
    split_ifs with hk
    · subst k; exact Finset.Subset.refl _
    · exact Finset.Subset.refl _

theorem HardStart.execute {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardStart initial capacity ignored s kind)
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources (a.x :: xs) a.state := by
  apply CertifiedRun.next h a.step
  intro i hi
  change i ∈ s.base.physical.pool.closedOutside \ s.base.physical.pool.closedOutside at hi
  simp at hi

theorem HardStart.maintains_current {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardStart initial capacity ignored s kind) :
    HardCurrent a.state kind a.bin := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change a.bin ∈ a.layout.owned (.inr (.inl kind))
    simp [HardStart.layout]
  · have hn : a.bin ∉ Finset.univ.map (s.layout.hardClosed kind) := by
      intro hi
      obtain ⟨i, _, he⟩ := Finset.mem_map.mp hi
      exact a.fresh (.inr (.inl kind)) (he ▸ s.layout.hardClosed_owned kind i)
    change a.bin ∉ a.layout.closed (.inr (.inl kind))
    have he : a.layout.closed (.inr (.inl kind)) = Finset.univ.map a.closed := by simp [HardStart.layout]
    rw [he]
    exact hn
  · simp [HardStart.state, FillUpExecution.packed]
  · cases kind <;> simp [HardStart.state, FillUpExecution.packed, CreditedPacking.put, a.empty,
      HardStart.layout, Layout.withHard, Methods.withHard, HardStart.method, HardMethod.pack, a.active_empty, Function.update]
  · have he : (a.layout.methods.hard kind).state.schedule.phase = (s.layout.methods.hard kind).state.schedule.phase := by
      cases kind <;> rfl
    change a.bin ∈ s.base.physical.pool.special ↔ (a.layout.methods.hard kind).state.schedule.phase = .special
    rw [he, a.phase]
    exact ⟨fun _ => rfl, fun _ => a.special⟩

end BinStretching.RuleOne.Controller
