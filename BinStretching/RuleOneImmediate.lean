module

public import BinStretching.FundedHistory
public import BinStretching.RuleOneLayouts

/-! # Big and top items: a fresh physical bin removed immediately -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

structure ImmediateOpening {m : ℕ} {ε : ℝ} (initial capacity ignored : Fin m → ℝ)
    (s : State m ε ignored) where
  bin : Fin m
  x : ℝ
  lower : 9 - ε ≤ x
  nonneg : 0 ≤ x
  within : x ≤ s.base.physical.packing.Φ
  fits : initial bin + (s.base.physical.packing.bins bin).sum + x ≤ capacity bin
  unused : bin ∈ s.base.physical.pool.unused
  untouched : bin ∉ s.base.physical.pool.touched
  fresh : ∀ k, bin ∉ s.layout.owned k
  top : bin ∉ s.base.physical.pool.special → 10 + 6 * ε ≤ x

def ImmediateOpening.address {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : ImmediateOpening initial capacity ignored s) :
    Fin (a.x :: s.layout.methods.immediate).length ↪ Fin m :=
  appendAddress s.layout.immediateAddress a.bin (a.fresh (.inr (.inr ())))

theorem ImmediateOpening.address_image {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : ImmediateOpening initial capacity ignored s) :
    Finset.univ.map a.address = insert a.bin (Finset.univ.map s.layout.immediateAddress) :=
  appendAddress_image _ _ _

noncomputable def ImmediateOpening.binding {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : ImmediateOpening initial capacity ignored s) :
    ItemBinding (a.x :: s.layout.methods.immediate) (Finset.univ.map a.address)
      (CreditedPacking.put s.base.physical.packing a.bin a.x) := by
  rw [a.address_image]
  exact s.layout.immediateBinding.after_open a.bin (a.fresh (.inr (.inr ()))) a.x

noncomputable def ImmediateOpening.layout {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : ImmediateOpening initial capacity ignored s) :
    Layout ε ignored (CreditedPacking.put s.base.physical.packing a.bin a.x) :=
  { s.layout.after_steps (CreditedPacking.Steps.pack (CreditedPacking.Steps.refl _) a.bin a.x a.nonneg a.within a.fits) with
    methods := s.layout.methods.withImmediate a.x a.lower
    immediateAddress := a.address
    immediateBinding := a.binding }

theorem ImmediateOpening.owned {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : ImmediateOpening initial capacity ignored s) (k : Family) :
    a.layout.owned k = if k = .inr (.inr ()) then insert a.bin (s.layout.owned k) else s.layout.owned k := by
  rcases k with k | (k | k)
  · rfl
  · rfl
  · cases k
    exact a.address_image

theorem ImmediateOpening.closed {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : ImmediateOpening initial capacity ignored s) (k : Family) :
    a.layout.closed k = if k = .inr (.inr ()) then insert a.bin (s.layout.closed k) else s.layout.closed k := by
  rcases k with k | (k | k)
  · rfl
  · rfl
  · cases k
    exact a.address_image

noncomputable def ImmediateOpening.state {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : ImmediateOpening initial capacity ignored s) (pool : BinPool.State m) : State m ε ignored :=
  ⟨FillUpExecution.packed s.base a.bin a.x pool s.base.table, s.funding, a.layout⟩

theorem ImmediateOpening.step {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : ImmediateOpening initial capacity ignored s) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch {a.bin} (BinPool.touch s.base.physical.pool a.bin) pool) :
    Step initial capacity ignored ε s [a.x] (a.state pool) := by
  refine ⟨Move.execute (FillUpExecution.Step.immediate s.base a.bin a.x a.nonneg a.within a.fits
    a.unused a.untouched pool batch), Evolution.immediate s.layout.methods a.x a.lower,
    FundingMove.idle _, Allocation.openBin (.inr (.inr ())) a.bin a.fresh ?_ ?_, ?_, ?_, rfl, rfl⟩
  · change a.layout.owned (.inr (.inr ())) ⊆ _
    simp [a.owned]
  · intro k hk
    change a.layout.owned k ⊆ _
    simp [a.owned, hk]
  · intro k
    change s.layout.closed k ⊆ a.layout.closed k
    rw [a.closed]
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  · change pool.closedSpecial ∪ pool.closedOutside ⊆ _
    rw [batch_histories batch]
    apply Finset.union_subset
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    · intro b hb
      have he := Finset.mem_singleton.mp hb
      subst b
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨.inr (.inr ()), Finset.mem_univ _, ?_⟩
      change a.bin ∈ a.layout.closed (.inr (.inr ()))
      simp [a.closed]

end BinStretching.RuleOne.Controller
