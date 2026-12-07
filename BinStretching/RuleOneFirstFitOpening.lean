module

public import BinStretching.FundedHistory
public import BinStretching.RuleOneLayouts
public import BinStretching.RuleOneFirstFitAllocation

/-!
# Opening a First Fit bin with its actual retirement and source funding

The successor's active set is computed from its final one or two bins.
The constructor proves allocation separation and ordinary removal coverage;
its inputs are the prescribed local rejection and physical placement facts.
-/

@[expose] public section

namespace BinStretching.RuleOne

def FFKind.tableKind : FFKind → FillUpStages.Kind
  | .firstSmall => .firstSmall
  | .secondSmall => .secondSmall
  | .easy => .easy
  | .quarter => .quarter
  | .large => .large
  | .quarterMinus => .quarterMinus

theorem FFKind.keep_pos (kind : FFKind) : 0 < kind.keep := by cases kind <;> decide

namespace Controller

inductive OpeningFunding {m : ℕ} : FFKind → StageOneFunding.State m → StageOneFunding.State m → Prop
  | ordinary (kind : FFKind) (notQuarter : kind ≠ .quarter) (notLarge : kind ≠ .large) (s) :
      OpeningFunding kind s s
  | quarter (s : StageOneFunding.State m) (running : s.finished = false) (b : Fin m)
      (available : b ∈ s.available) : OpeningFunding .quarter s (StageOneFunding.quarter s b)
  | large (s : StageOneFunding.State m) (running : s.finished = false) (selected : Finset (Fin m))
      (available : selected ⊆ s.available) (count : selected.card = 3) :
      OpeningFunding .large s (StageOneFunding.large s selected)

theorem OpeningFunding.move {m : ℕ} {kind : FFKind} {s t : StageOneFunding.State m}
    (h : OpeningFunding kind s t) : FundingMove s t := by
  cases h with
  | ordinary => exact FundingMove.idle _
  | quarter s running b available => exact FundingMove.spend (StageOneFunding.Step.quarter s running b available)
  | large s running selected available count => exact FundingMove.spend (StageOneFunding.Step.large s running selected available count)

theorem OpeningFunding.counts {m : ℕ} {kind : FFKind} {s t : StageOneFunding.State m}
    (h : OpeningFunding kind s t) :
    t.quarterBins = s.quarterBins + (if kind = .quarter then 1 else 0) ∧
      t.largeBins = s.largeBins + (if kind = .large then 1 else 0) := by
  cases h with
  | ordinary kind hq hl => simp [hq, hl]
  | quarter => simp [StageOneFunding.quarter]
  | large => simp [StageOneFunding.large]

structure FFOpening {m : ℕ} {ε : ℝ} (initial capacity ignored : Fin m → ℝ)
    (s : State m ε ignored) (kind : FFKind) where
  j : Fin (s.layout.methods.ff kind).n
  x : ℝ
  next : j.val = (s.layout.methods.ff kind).state.opened
  nonneg : 0 ≤ x
  size : ∀ i, i ≤ j → x ≤ (s.layout.methods.ff kind).upper i
  lower : kind.itemLower ε x
  fits : ((s.layout.methods.ff kind).state.bins j).sum + x ≤ (s.layout.methods.ff kind).capacity j
  first : ∀ i, i < j → (s.layout.methods.ff kind).capacity i < ((s.layout.methods.ff kind).state.bins i).sum + x
  bin : Fin m
  unused : bin ∈ s.base.physical.pool.unused
  untouched : bin ∉ s.base.physical.pool.touched
  fresh : ∀ k, bin ∉ s.layout.owned k
  release : (s.layout.methods.ff kind).released j ≤ ignored bin
  within : x ≤ s.base.physical.packing.Φ
  physicalFits : initial bin + (s.base.physical.packing.bins bin).sum + x ≤ capacity bin
  active : s.base.table.active kind.tableKind = (s.layout.ffBinding kind).active
  enabled : kind.keep ≤ FillUpStages.activeQuota s.base.table.stage kind.tableKind
  inside : kind.tableKind ∉ FillUpStages.outsideKinds → bin ∈ s.base.physical.pool.special
  funding : StageOneFunding.State m
  funds : OpeningFunding kind s.funding funding

def FFOpening.method {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFOpening initial capacity ignored s kind) : FFMethod ε kind :=
  (s.layout.methods.ff kind).openBin a.j a.x a.next a.nonneg a.size a.lower a.fits a.first

noncomputable def FFOpening.binding {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFOpening initial capacity ignored s kind) :
    FFBinding a.method.run a.method.released ignored (CreditedPacking.put s.base.physical.packing a.bin a.x) :=
  (s.layout.ffBinding kind).after_open a.j a.next a.bin (a.fresh (.inl kind)) a.x a.release a.method.run

noncomputable def FFOpening.layout {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFOpening initial capacity ignored s kind) :
    Layout ε ignored (CreditedPacking.put s.base.physical.packing a.bin a.x) :=
  (s.layout.after_steps (CreditedPacking.Steps.pack (CreditedPacking.Steps.refl _) a.bin a.x
    a.nonneg a.within a.physicalFits)).withFF kind a.method a.binding

noncomputable def FFOpening.state {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFOpening initial capacity ignored s kind)
    (pool : BinPool.State m) : State m ε ignored :=
  ⟨FillUpExecution.packed s.base a.bin a.x pool
    {s.base.table with active := Function.update s.base.table.active kind.tableKind a.binding.active}, a.funding, a.layout⟩

theorem FFOpening.active_properties {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFOpening initial capacity ignored s kind) :
    a.bin ∈ a.binding.active ∧ a.binding.active ⊆ insert a.bin (s.base.table.active kind.tableKind) ∧
      s.base.table.active kind.tableKind \ a.binding.active ⊆ Finset.univ.map a.binding.closureAddress := by
  rw [a.active]
  exact (s.layout.ffBinding kind).after_open_active a.j a.next a.bin (a.fresh (.inl kind))
    a.x a.release a.method.run kind.keep_pos

theorem FFOpening.step {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFOpening initial capacity ignored s kind)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ a.binding.active)
      (BinPool.touch s.base.physical.pool a.bin) pool) :
    Step initial capacity ignored ε s [a.x] (a.state pool) := by
  refine ⟨Move.execute (FillUpExecution.Step.openBin s.base kind.tableKind a.bin a.x a.nonneg
    a.within a.physicalFits a.unused a.untouched a.binding.active a.active_properties.1
    a.active_properties.2.1 (a.binding.active_card.trans a.enabled) a.inside pool batch),
    Evolution.ffOpen s.layout.methods kind a.j a.x a.next a.nonneg a.size a.lower a.fits a.first,
    a.funds.move, Allocation.openBin (.inl kind) a.bin a.fresh ?_ ?_, ?_, ?_, ?_, ?_⟩
  · change a.layout.owned (.inl kind) ⊆ _
    dsimp only [FFOpening.layout]
    rw [Layout.withFF_owned, ite_eq_left rfl]
    exact ((s.layout.ffBinding kind).after_open_owned a.j a.next a.bin (a.fresh (.inl kind))
      a.x a.release a.method.run).le
  · intro k hk
    change a.layout.owned k ⊆ _
    simpa only [FFOpening.layout, Layout.withFF_owned, ite_eq_right hk, Layout.after_steps_owned]
      using Finset.Subset.refl (s.layout.owned k)
  · intro k
    change s.layout.closed k ⊆ a.layout.closed k
    simp only [FFOpening.layout, Layout.withFF_closed, Layout.after_steps_closed]
    split_ifs with hk
    · subst k
      exact (s.layout.ffBinding kind).after_open_closed a.j a.next a.bin (a.fresh (.inl kind))
        a.x a.release a.method.run
    · exact Finset.Subset.refl _
  · change pool.closedSpecial ∪ pool.closedOutside ⊆ _
    rw [batch_histories batch]
    apply Finset.union_subset
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · intro b hb
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨.inl kind, Finset.mem_univ _, ?_⟩
      change b ∈ a.layout.closed (.inl kind)
      simp only [FFOpening.layout, Layout.withFF_closed]
      exact a.active_properties.2.2 hb
  · have hc := a.funds.counts.1
    cases kind <;> simp [FFOpening.state, FFOpening.layout, Layout.withFF, Methods.withFF,
      Layout.after_steps, FFOpening.method, FFMethod.openBin, OrderedFirstFit.put, Function.update] at hc ⊢ <;> omega
  · have hc := a.funds.counts.2
    cases kind <;> simp [FFOpening.state, FFOpening.layout, Layout.withFF, Methods.withFF,
      Layout.after_steps, FFOpening.method, FFMethod.openBin, OrderedFirstFit.put, Function.update] at hc ⊢ <;> omega

theorem FFOpening.maintains_active {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFOpening initial capacity ignored s kind) (pool : BinPool.State m) :
    (a.state pool).base.table.active kind.tableKind = ((a.state pool).layout.ffBinding kind).active := by
  cases kind <;> rfl

end Controller
end BinStretching.RuleOne
