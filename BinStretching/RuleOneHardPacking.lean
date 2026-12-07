module

public import BinStretching.FundedHistory
public import BinStretching.RuleOneLayouts
public import BinStretching.HardGroupCertificates

/-! # Quota insertions bound to the current physical bin -/

@[expose] public section

namespace BinStretching.QuotaGroups

/-- Capacity only depends on the items in the current bin. Completed
bins may have used a different upper threshold in an earlier stage. -/
theorem Run.active_capacity_local {ρ lower : ℝ} {quota : GroupSchedule.Phase → ℕ}
    (hq : ∀ phase, 0 < quota phase) {xs : List ℝ} {s : State}
    (h : Run ρ quota lower xs s) (upper initial capacity : ℝ)
    (hu : 0 ≤ upper) (sizes : ∀ x ∈ s.active, x ≤ upper)
    (bound : initial + (quota s.schedule.phase : ℝ) * upper ≤ capacity) :
    initial + s.active.sum ≤ capacity := by
  have hs := list_sum_le_length_mul s.active upper sizes
  have hc : (s.active.length : ℝ) ≤ (quota s.schedule.phase : ℝ) :=
    by exact_mod_cast h.active_quota hq
  have hm := mul_le_mul_of_nonneg_right hc hu
  linarith

end BinStretching.QuotaGroups

namespace BinStretching.RuleOne

def HardKind.tableKind : HardKind → FillUpStages.Kind
  | .quarterPlus => .quarterPlus
  | .largeMinus => .largeMinus
  | .largePlusBefore | .largePlusAfter => .largePlus

theorem HardKind.outside (kind : HardKind) : kind.tableKind ∈ FillUpStages.outsideKinds := by
  cases kind <;> simp [HardKind.tableKind, FillUpStages.outsideKinds]

theorem HardKind.quota_pos (kind : HardKind) (phase : GroupSchedule.Phase) : 0 < kind.quota phase := by
  cases kind <;> cases phase <;> decide

theorem HardMethod.certificate {ε : ℝ} {kind : HardKind} (a : HardMethod ε kind)
    (phase : a.state.schedule.phase = .outside)
    (full : a.state.active.length = kind.quota a.state.schedule.phase) : OutsideCertificate ε a.state.active := by
  cases kind with
  | quarterPlus => exact quarterPlus_closed_certificate a.beta_upper a.run phase full (List.Sublist.refl _)
  | largeMinus => exact largeMinus_closed_certificate a.run phase full (List.Sublist.refl _)
  | largePlusBefore => exact largePlus_closed_certificate a.beta_upper a.run phase full (List.Sublist.refl _)
  | largePlusAfter => exact largePlus_closed_certificate a.beta_upper a.run phase full (List.Sublist.refl _)

namespace Controller

structure HardCurrent {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (s : State m ε ignored) (kind : HardKind) (current : Fin m) : Prop where
  owned : current ∈ s.layout.hardOwned kind
  unclosed : current ∉ Finset.univ.map (s.layout.hardClosed kind)
  active : s.base.table.active kind.tableKind = {current}
  contents : s.base.physical.packing.bins current = (s.layout.methods.hard kind).state.active
  phase : current ∈ s.base.physical.pool.special ↔ (s.layout.methods.hard kind).state.schedule.phase = .special

theorem HardCurrent.touched {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} {current : Fin m} (b : HardCurrent s kind current)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical) : current ∈ s.base.physical.pool.touched := by
  have ha : current ∈ FillUpStages.activeBins s.base.table.active :=
    Finset.mem_biUnion.mpr ⟨kind.tableKind, Finset.mem_univ _, by rw [b.active]; simp⟩
  rw [tracked.half] at ha
  exact (Finset.mem_inter.mp ha).2

structure HardPacking {m : ℕ} {ε : ℝ} (initial capacity ignored : Fin m → ℝ)
    (s : State m ε ignored) (kind : HardKind) where
  current : Fin m
  binding : HardCurrent s kind current
  x : ℝ
  lower : kind.lower ε (s.layout.methods.hard kind).β ≤ x
  nonneg : 0 ≤ x
  room : (s.layout.methods.hard kind).state.active.length < kind.quota (s.layout.methods.hard kind).state.schedule.phase
  within : x ≤ s.base.physical.packing.Φ
  upper : ℝ
  upper_nonneg : 0 ≤ upper
  sizes : ∀ y ∈ x :: (s.layout.methods.hard kind).state.active, y ≤ upper
  capacityQuota : initial current + (kind.quota (s.layout.methods.hard kind).state.schedule.phase : ℝ) * upper ≤ capacity current

def HardPacking.method {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardPacking initial capacity ignored s kind) : HardMethod ε kind :=
  (s.layout.methods.hard kind).pack a.x a.lower a.nonneg a.room

theorem HardPacking.fits {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardPacking initial capacity ignored s kind) :
    initial a.current + (s.base.physical.packing.bins a.current).sum + a.x ≤ capacity a.current := by
  have hc := a.method.run.active_capacity_local kind.quota_pos a.upper (initial a.current) (capacity a.current)
    a.upper_nonneg a.sizes a.capacityQuota
  change initial a.current + (a.x :: (s.layout.methods.hard kind).state.active).sum ≤ capacity a.current at hc
  rw [a.binding.contents, List.sum_cons] at *
  linarith

noncomputable def HardPacking.layout {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardPacking initial capacity ignored s kind) :
    Layout ε ignored (CreditedPacking.put s.base.physical.packing a.current a.x) :=
  (s.layout.after_steps (CreditedPacking.Steps.pack (CreditedPacking.Steps.refl _) a.current a.x
    a.nonneg a.within a.fits)).withHard kind a.method (s.layout.hardOwned kind)
      ((s.layout.hardBinding kind).after_insert a.current a.binding.owned a.x)
      (s.layout.hardClosed kind) (s.layout.hardClosed_owned kind)

noncomputable def HardPacking.state {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardPacking initial capacity ignored s kind) : State m ε ignored :=
  ⟨FillUpExecution.packed s.base a.current a.x (BinPool.touch s.base.physical.pool a.current) s.base.table,
    s.funding, a.layout⟩

theorem HardPacking.step {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardPacking initial capacity ignored s kind)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical) :
    Step initial capacity ignored ε s [a.x] a.state := by
  refine ⟨Move.execute (FillUpExecution.Step.existing s.base a.current a.x a.nonneg a.within a.fits
    (Or.inl (a.binding.touched tracked))), Evolution.hardPack s.layout.methods kind a.x a.lower a.nonneg a.room,
    FundingMove.idle _, Allocation.stable ?_, ?_,
    Finset.subset_union_left.trans Finset.subset_union_left, rfl, rfl⟩
  · intro k
    rcases k with k | (k | k)
    · exact Finset.Subset.refl _
    · cases kind <;> cases k <;> exact Finset.Subset.refl _
    · exact Finset.Subset.refl _
  · intro k
    rcases k with k | (k | k)
    · exact Finset.Subset.refl _
    · cases kind <;> cases k <;> exact Finset.Subset.refl _
    · exact Finset.Subset.refl _

theorem HardPacking.execute {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardPacking initial capacity ignored s kind)
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources (a.x :: xs) a.state := by
  apply CertifiedRun.next h (a.step h.invariants.1.components.1.tracked)
  intro i hi
  change i ∈ s.base.physical.pool.closedOutside \ s.base.physical.pool.closedOutside at hi
  simp at hi

theorem HardPacking.maintains_current {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardPacking initial capacity ignored s kind) :
    HardCurrent a.state kind a.current := by
  cases kind <;> exact ⟨a.binding.owned, a.binding.unclosed, a.binding.active,
    by simpa [HardPacking.state, HardPacking.layout, HardPacking.method, Layout.withHard, Methods.withHard,
      FillUpExecution.packed, CreditedPacking.put, HardMethod.pack] using congrArg (List.cons a.x) a.binding.contents,
    a.binding.phase⟩

end Controller
end BinStretching.RuleOne
