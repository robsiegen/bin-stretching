module

public import BinStretching.RuleOnePhysicalFirstFit
public import BinStretching.RuleOneMixedSteps
public import BinStretching.RuleOneHardAdvance
public import BinStretching.RuleOneHardStart
public import BinStretching.RuleOneImmediate
public import BinStretching.RuleOnePersistence

/-!
# Live First Fit bindings survive interleaved packing methods

The selected trace records its insertion. Other traces are unchanged
because ownership is disjoint. A retained retired trace need not stay
exact; any live trace remains exact when the insertion is outside its
owned bins.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

theorem Run.fresh_for_other {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    {first second : Family} (different : first ≠ second) (b : Fin m) (owned : b ∈ s.layout.owned first) :
    b ∉ s.layout.owned second :=
  fun other => Finset.disjoint_left.mp (h.valid.1 different) owned other

theorem FFPacking.other_exact {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored} {kind : FFKind}
    (a : FFPacking initial capacity ignored s kind)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (other : FFKind) (different : other ≠ kind)
    (exact : (s.layout.ffBinding other).Exact initial capacity) :
    (a.state.layout.ffBinding other).Exact initial capacity := by
  have owned : (s.layout.ffBinding kind).address ⟨a.j.val, a.opened⟩ ∈ s.layout.owned (.inl kind) :=
    Finset.mem_map.mpr ⟨⟨a.j.val, a.opened⟩, Finset.mem_univ _, rfl⟩
  have fresh := h.fresh_for_other (second := .inl other) (by
    intro he
    exact different (Sum.inl.inj he).symm) _ owned
  have next := exact.after_unrelated _ a.x fresh a.nonneg a.within a.physicalFits
  cases kind <;> cases other <;> first | exact False.elim (different rfl) | exact next

theorem FFOpening.other_exact {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFOpening initial capacity ignored s kind)
    (other : FFKind) (different : other ≠ kind)
    (exact : (s.layout.ffBinding other).Exact initial capacity) (pool : BinPool.State m) :
    ((a.state pool).layout.ffBinding other).Exact initial capacity := by
  have next := exact.after_unrelated a.bin a.x (a.fresh (.inl other)) a.nonneg a.within a.physicalFits
  cases kind <;> cases other <;> first | exact False.elim (different rfl) | exact next

def MixedInsertion.from_physical {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind}
    (exact : (s.layout.ffBinding kind).Exact initial capacity)
    (j : Fin (s.layout.methods.ff kind).n)
    (closed : j.val + kind.keep < (s.layout.methods.ff kind).state.opened)
    (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ s.base.physical.packing.Φ)
    (fits : initial ((s.layout.ffBinding kind).address ⟨j.val, by omega⟩) +
      (s.base.physical.packing.bins ((s.layout.ffBinding kind).address ⟨j.val, by omega⟩)).sum + x ≤
        capacity ((s.layout.ffBinding kind).address ⟨j.val, by omega⟩))
    (removed : (s.layout.ffBinding kind).address ⟨j.val, by omega⟩ ∉ s.base.physical.pool.unused) :
    MixedInsertion initial capacity ignored s kind :=
  ⟨j, closed, x, nonneg, (exact.fits ⟨j.val, by omega⟩ x).mpr fits, within, fits, removed⟩

theorem MixedInsertion.exact {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : MixedInsertion initial capacity ignored s kind)
    (exact : (s.layout.ffBinding kind).Exact initial capacity) :
    (a.state.layout.ffBinding kind).Exact initial capacity := by
  cases kind <;> exact exact.after_insert a.j (by have := a.closed; omega) a.x _ _

theorem MixedInsertion.other_exact {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored} {kind : FFKind}
    (a : MixedInsertion initial capacity ignored s kind)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (other : FFKind) (different : other ≠ kind)
    (exact : (s.layout.ffBinding other).Exact initial capacity) :
    (a.state.layout.ffBinding other).Exact initial capacity := by
  have owned : a.bin ∈ s.layout.owned (.inl kind) :=
    Finset.mem_map.mpr ⟨⟨a.j.val, by have := a.closed; omega⟩, Finset.mem_univ _, rfl⟩
  have fresh := h.fresh_for_other (second := .inl other) (by
    intro he
    exact different (Sum.inl.inj he).symm) _ owned
  have next := exact.after_unrelated a.bin a.x fresh a.nonneg a.within a.physicalFits
  cases kind <;> cases other <;> first | exact False.elim (different rfl) | exact next

theorem HardPacking.ff_exact {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored} {kind : HardKind}
    (a : HardPacking initial capacity ignored s kind)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (other : FFKind) (exact : (s.layout.ffBinding other).Exact initial capacity) :
    (a.state.layout.ffBinding other).Exact initial capacity := by
  have fresh := h.fresh_for_other (first := .inr (.inl kind)) (second := .inl other)
    (by simp) a.current a.binding.owned
  exact exact.after_unrelated a.current a.x fresh a.nonneg a.within a.fits

theorem HardAdvance.ff_exact {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardAdvance initial capacity ignored s kind)
    (other : FFKind) (exact : (s.layout.ffBinding other).Exact initial capacity) (pool : BinPool.State m) :
    ((a.state pool).layout.ffBinding other).Exact initial capacity :=
  exact.after_unrelated a.bin a.x (a.fresh (.inl other)) a.nonneg a.within a.fits

theorem HardStart.ff_exact {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (a : HardStart initial capacity ignored s kind)
    (other : FFKind) (exact : (s.layout.ffBinding other).Exact initial capacity) :
    (a.state.layout.ffBinding other).Exact initial capacity :=
  exact.after_unrelated a.bin a.x (a.fresh (.inl other)) a.nonneg a.within a.fits

theorem ImmediateOpening.ff_exact {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : ImmediateOpening initial capacity ignored s)
    (other : FFKind) (exact : (s.layout.ffBinding other).Exact initial capacity) (pool : BinPool.State m) :
    ((a.state pool).layout.ffBinding other).Exact initial capacity :=
  exact.after_unrelated a.bin a.x (a.fresh (.inl other)) a.nonneg a.within a.fits

theorem State.retained_exact {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (s : State m ε ignored) (b : Fin m) (x : ℝ) (nonneg : 0 ≤ x)
    (within : x ≤ s.base.physical.packing.Φ)
    (fits : initial b + (s.base.physical.packing.bins b).sum + x ≤ capacity b)
    (other : FFKind) (fresh : b ∉ s.layout.owned (.inl other))
    (exact : (s.layout.ffBinding other).Exact initial capacity) :
    ((s.retained b x nonneg within fits).layout.ffBinding other).Exact initial capacity :=
  exact.after_unrelated b x fresh nonneg within fits

theorem State.promoted_exact {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (s : State m ε ignored) (pool : BinPool.State m) (other : FFKind)
    (exact : (s.layout.ffBinding other).Exact initial capacity) :
    ((s.promoted pool).layout.ffBinding other).Exact initial capacity := exact

theorem State.cleared_exact {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (s : State m ε ignored) (table : FillUpStages.State (Fin m)) (pool : BinPool.State m) (other : FFKind)
    (exact : (s.layout.ffBinding other).Exact initial capacity) :
    ((s.cleared table pool).layout.ffBinding other).Exact initial capacity := exact

theorem State.finishedFunding_exact {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (s : State m ε ignored) (other : FFKind)
    (exact : (s.layout.ffBinding other).Exact initial capacity) :
    (s.finishedFunding.layout.ffBinding other).Exact initial capacity := exact

end BinStretching.RuleOne.Controller
