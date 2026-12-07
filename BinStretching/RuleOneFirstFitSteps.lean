module

public import BinStretching.FundedHistory
public import BinStretching.RuleOneLayouts

/-! # First Fit insertions execute the local and physical traces together -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

noncomputable def State.ffPacked {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (s : State m ε ignored) (kind : FFKind) (j : Fin (s.layout.methods.ff kind).n) (x : ℝ)
    (opened : j.val < (s.layout.methods.ff kind).state.opened) (nonneg : 0 ≤ x)
    (size : ∀ i, i ≤ j → x ≤ (s.layout.methods.ff kind).upper i) (lower : kind.itemLower ε x)
    (fits : ((s.layout.methods.ff kind).state.bins j).sum + x ≤ (s.layout.methods.ff kind).capacity j)
    (first : ∀ i, i < j → (s.layout.methods.ff kind).capacity i <
      ((s.layout.methods.ff kind).state.bins i).sum + x)
    (within : x ≤ s.base.physical.packing.Φ)
    (physicalFits : initial ((s.layout.ffBinding kind).address ⟨j.val, opened⟩) +
      (s.base.physical.packing.bins ((s.layout.ffBinding kind).address ⟨j.val, opened⟩)).sum + x ≤
        capacity ((s.layout.ffBinding kind).address ⟨j.val, opened⟩)) : State m ε ignored := by
  let b := (s.layout.ffBinding kind).address ⟨j.val, opened⟩
  let a := (s.layout.methods.ff kind).pack j x opened nonneg size lower fits first
  let steps := CreditedPacking.Steps.pack (CreditedPacking.Steps.refl _) b x nonneg within physicalFits
  let binding : FFBinding a.run a.released ignored (CreditedPacking.put s.base.physical.packing b x) :=
    (s.layout.ffBinding kind).after_insert j opened x a.state.own a.run
  exact ⟨FillUpExecution.packed s.base b x (BinPool.touch s.base.physical.pool b) s.base.table,
    s.funding, (s.layout.after_steps steps).withFF kind a binding⟩

theorem Step.ff_pack {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (s : State m ε ignored) (kind : FFKind) (j : Fin (s.layout.methods.ff kind).n) (x : ℝ)
    (opened : j.val < (s.layout.methods.ff kind).state.opened) (nonneg : 0 ≤ x)
    (size : ∀ i, i ≤ j → x ≤ (s.layout.methods.ff kind).upper i) (lower : kind.itemLower ε x)
    (fits : ((s.layout.methods.ff kind).state.bins j).sum + x ≤ (s.layout.methods.ff kind).capacity j)
    (first : ∀ i, i < j → (s.layout.methods.ff kind).capacity i <
      ((s.layout.methods.ff kind).state.bins i).sum + x)
    (within : x ≤ s.base.physical.packing.Φ)
    (physicalFits : initial ((s.layout.ffBinding kind).address ⟨j.val, opened⟩) +
      (s.base.physical.packing.bins ((s.layout.ffBinding kind).address ⟨j.val, opened⟩)).sum + x ≤
        capacity ((s.layout.ffBinding kind).address ⟨j.val, opened⟩))
    (used : (s.layout.ffBinding kind).address ⟨j.val, opened⟩ ∈ s.base.physical.pool.touched ∨
      (s.layout.ffBinding kind).address ⟨j.val, opened⟩ ∉ s.base.physical.pool.unused) :
    Step initial capacity ignored ε s [x]
      (s.ffPacked kind j x opened nonneg size lower fits first within physicalFits) := by
  dsimp only [State.ffPacked, FillUpExecution.packed]
  refine ⟨Move.execute (FillUpExecution.Step.existing s.base _ x nonneg within physicalFits used),
    Evolution.ffPack s.layout.methods kind j x opened nonneg size lower fits first,
    FundingMove.idle _, Allocation.stable ?_, ?_,
    Finset.subset_union_left.trans Finset.subset_union_left, ?_, ?_⟩
  · intro k
    change ((s.layout.after_steps _).withFF kind _ _).owned k ⊆ s.layout.owned k
    dsimp only [FFMethod.pack, OrderedFirstFit.put]
    rw [Layout.withFF_owned, Layout.after_steps_owned]
    split_ifs with hk
    · subst k
      exact Finset.Subset.refl _
    · exact Finset.Subset.refl _
  · intro k
    change s.layout.closed k ⊆ ((s.layout.after_steps _).withFF kind _ _).closed k
    dsimp only [FFMethod.pack, OrderedFirstFit.put]
    rw [Layout.withFF_closed, Layout.after_steps_closed]
    split_ifs with hk
    · subst k
      exact Finset.Subset.refl _
    · exact Finset.Subset.refl _
  · cases kind <;> rfl
  · cases kind <;> rfl

theorem CertifiedRun.ff_pack {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (kind : FFKind) (j : Fin (s.layout.methods.ff kind).n) (x : ℝ)
    (opened : j.val < (s.layout.methods.ff kind).state.opened) (nonneg : 0 ≤ x)
    (size : ∀ i, i ≤ j → x ≤ (s.layout.methods.ff kind).upper i) (lower : kind.itemLower ε x)
    (fits : ((s.layout.methods.ff kind).state.bins j).sum + x ≤ (s.layout.methods.ff kind).capacity j)
    (first : ∀ i, i < j → (s.layout.methods.ff kind).capacity i <
      ((s.layout.methods.ff kind).state.bins i).sum + x)
    (within : x ≤ s.base.physical.packing.Φ)
    (physicalFits : initial ((s.layout.ffBinding kind).address ⟨j.val, opened⟩) +
      (s.base.physical.packing.bins ((s.layout.ffBinding kind).address ⟨j.val, opened⟩)).sum + x ≤
        capacity ((s.layout.ffBinding kind).address ⟨j.val, opened⟩)) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources (x :: xs)
      (s.ffPacked kind j x opened nonneg size lower fits first within physicalFits) := by
  have touched : (s.layout.ffBinding kind).address ⟨j.val, opened⟩ ∈ s.base.physical.pool.touched := by
    apply (h.invariants.1.components.1.physical.components.2.2 _).mpr
    exact (s.layout.ffBinding kind).nonempty (s.layout.methods.ff kind).capacity_nonneg ⟨j.val, opened⟩
  apply CertifiedRun.next h (Step.ff_pack s kind j x opened nonneg size lower fits first within physicalFits (Or.inl touched))
  intro i hi
  change i ∈ s.base.physical.pool.closedOutside \ s.base.physical.pool.closedOutside at hi
  simp at hi

end BinStretching.RuleOne.Controller
