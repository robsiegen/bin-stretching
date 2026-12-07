module

public import BinStretching.FundedHistory
public import BinStretching.RuleOneLayouts

/-!
# Other item types may use already removed bins

An active First Fit trace records the additional contents of its closed
bin. A retired trace may instead be retained, because its final prefix
estimate remains a lower bound for the growing physical lists.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

structure MixedInsertion {m : ℕ} {ε : ℝ} (initial capacity ignored : Fin m → ℝ)
    (s : State m ε ignored) (kind : FFKind) where
  j : Fin (s.layout.methods.ff kind).n
  closed : j.val + kind.keep < (s.layout.methods.ff kind).state.opened
  x : ℝ
  nonneg : 0 ≤ x
  fits : ((s.layout.methods.ff kind).state.bins j).sum + x ≤ (s.layout.methods.ff kind).capacity j
  within : x ≤ s.base.physical.packing.Φ
  physicalFits : initial ((s.layout.ffBinding kind).address ⟨j.val, by omega⟩) +
    (s.base.physical.packing.bins ((s.layout.ffBinding kind).address ⟨j.val, by omega⟩)).sum + x ≤
      capacity ((s.layout.ffBinding kind).address ⟨j.val, by omega⟩)
  removed : (s.layout.ffBinding kind).address ⟨j.val, by omega⟩ ∉ s.base.physical.pool.unused

def MixedInsertion.bin {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : MixedInsertion initial capacity ignored s kind) : Fin m :=
  (s.layout.ffBinding kind).address ⟨a.j.val, by have := a.closed; omega⟩

def MixedInsertion.method {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : MixedInsertion initial capacity ignored s kind) : FFMethod ε kind :=
  (s.layout.methods.ff kind).extra a.j a.x a.closed a.nonneg a.fits

noncomputable def MixedInsertion.binding {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : MixedInsertion initial capacity ignored s kind) :
    FFBinding a.method.run a.method.released ignored (CreditedPacking.put s.base.physical.packing a.bin a.x) :=
  (s.layout.ffBinding kind).after_insert a.j (by have := a.closed; omega) a.x
    (s.layout.methods.ff kind).state.own a.method.run

noncomputable def MixedInsertion.layout {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : MixedInsertion initial capacity ignored s kind) :
    Layout ε ignored (CreditedPacking.put s.base.physical.packing a.bin a.x) :=
  (s.layout.after_steps (CreditedPacking.Steps.pack (CreditedPacking.Steps.refl _) a.bin a.x
    a.nonneg a.within a.physicalFits)).withFF kind a.method a.binding

noncomputable def MixedInsertion.state {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : MixedInsertion initial capacity ignored s kind) : State m ε ignored :=
  ⟨FillUpExecution.packed s.base a.bin a.x (BinPool.touch s.base.physical.pool a.bin) s.base.table, s.funding, a.layout⟩

theorem MixedInsertion.step {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : MixedInsertion initial capacity ignored s kind) :
    Step initial capacity ignored ε s [a.x] a.state := by
  refine ⟨Move.execute (FillUpExecution.Step.existing s.base a.bin a.x a.nonneg a.within a.physicalFits
    (Or.inr a.removed)), Evolution.ffExtra s.layout.methods kind a.j a.x a.closed a.nonneg a.fits,
    FundingMove.idle _, Allocation.stable ?_, ?_,
    Finset.subset_union_left.trans Finset.subset_union_left, ?_, ?_⟩
  · intro k
    change a.layout.owned k ⊆ s.layout.owned k
    simp only [MixedInsertion.layout, Layout.withFF_owned, Layout.after_steps_owned]
    split_ifs with hk
    · subst k; exact Finset.Subset.refl _
    · exact Finset.Subset.refl _
  · intro k
    change s.layout.closed k ⊆ a.layout.closed k
    simp only [MixedInsertion.layout, Layout.withFF_closed, Layout.after_steps_closed]
    split_ifs with hk
    · subst k; exact Finset.Subset.refl _
    · exact Finset.Subset.refl _
  · cases kind <;> rfl
  · cases kind <;> rfl

theorem MixedInsertion.execute {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : MixedInsertion initial capacity ignored s kind)
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources (a.x :: xs) a.state := by
  apply CertifiedRun.next h a.step
  intro i hi
  change i ∈ s.base.physical.pool.closedOutside \ s.base.physical.pool.closedOutside at hi
  simp at hi

noncomputable def State.retained {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (s : State m ε ignored) (b : Fin m) (x : ℝ) (nonneg : 0 ≤ x)
    (within : x ≤ s.base.physical.packing.Φ)
    (fits : initial b + (s.base.physical.packing.bins b).sum + x ≤ capacity b) : State m ε ignored :=
  ⟨FillUpExecution.packed s.base b x (BinPool.touch s.base.physical.pool b) s.base.table, s.funding,
    s.layout.after_steps (CreditedPacking.Steps.pack (CreditedPacking.Steps.refl _) b x nonneg within fits)⟩

theorem Step.retained {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (s : State m ε ignored) (b : Fin m) (x : ℝ) (nonneg : 0 ≤ x)
    (within : x ≤ s.base.physical.packing.Φ)
    (fits : initial b + (s.base.physical.packing.bins b).sum + x ≤ capacity b)
    (removed : b ∉ s.base.physical.pool.unused) :
    Step initial capacity ignored ε s [x] (s.retained b x nonneg within fits) := by
  refine ⟨Move.execute (FillUpExecution.Step.existing s.base b x nonneg within fits (Or.inr removed)),
    Evolution.retain s.layout.methods x, FundingMove.idle _, Allocation.stable ?_, ?_,
    Finset.subset_union_left.trans Finset.subset_union_left, rfl, rfl⟩
  · intro k
    rcases k with k | (k | k) <;> exact Finset.Subset.refl _
  · intro k
    rcases k with k | (k | k) <;> exact Finset.Subset.refl _

theorem CertifiedRun.retained {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (b : Fin m) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ s.base.physical.packing.Φ)
    (fits : initial b + (s.base.physical.packing.bins b).sum + x ≤ capacity b)
    (removed : b ∉ s.base.physical.pool.unused) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources (x :: xs) (s.retained b x nonneg within fits) := by
  apply CertifiedRun.next h (Step.retained s b x nonneg within fits removed)
  intro i hi
  change i ∈ s.base.physical.pool.closedOutside \ s.base.physical.pool.closedOutside at hi
  simp at hi

end BinStretching.RuleOne.Controller
