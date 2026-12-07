module

public import BinStretching.RuleOneExactBindings
public import BinStretching.RuleOneFirstFitSteps
public import BinStretching.RuleOneFirstFitCertificates

/-!
# Physical First Fit decisions construct controller operations

An exact live binding translates actual capacity tests and rejections.
The caller supplies the physical decision; the local trace conditions,
freshness, and new-bin empty-list facts are derived below.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

structure FFPacking {m : ℕ} {ε : ℝ} (initial capacity ignored : Fin m → ℝ)
    (s : State m ε ignored) (kind : FFKind) where
  j : Fin (s.layout.methods.ff kind).n
  x : ℝ
  opened : j.val < (s.layout.methods.ff kind).state.opened
  nonneg : 0 ≤ x
  size : ∀ i, i ≤ j → x ≤ (s.layout.methods.ff kind).upper i
  lower : kind.itemLower ε x
  fits : ((s.layout.methods.ff kind).state.bins j).sum + x ≤ (s.layout.methods.ff kind).capacity j
  first : ∀ i, i < j → (s.layout.methods.ff kind).capacity i < ((s.layout.methods.ff kind).state.bins i).sum + x
  within : x ≤ s.base.physical.packing.Φ
  physicalFits : initial ((s.layout.ffBinding kind).address ⟨j.val, opened⟩) +
    (s.base.physical.packing.bins ((s.layout.ffBinding kind).address ⟨j.val, opened⟩)).sum + x ≤
      capacity ((s.layout.ffBinding kind).address ⟨j.val, opened⟩)

noncomputable def FFPacking.state {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFPacking initial capacity ignored s kind) : State m ε ignored :=
  s.ffPacked kind a.j a.x a.opened a.nonneg a.size a.lower a.fits a.first a.within a.physicalFits

theorem FFPacking.execute {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored} {kind : FFKind}
    (a : FFPacking initial capacity ignored s kind)
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources (a.x :: xs) a.state :=
  h.ff_pack kind a.j a.x a.opened a.nonneg a.size a.lower a.fits a.first a.within a.physicalFits

def FFPacking.from_physical {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind}
    (exact : (s.layout.ffBinding kind).Exact initial capacity)
    (j : Fin (s.layout.methods.ff kind).n) (x : ℝ)
    (opened : j.val < (s.layout.methods.ff kind).state.opened) (nonneg : 0 ≤ x)
    (size : ∀ i, i ≤ j → x ≤ (s.layout.methods.ff kind).upper i) (lower : kind.itemLower ε x)
    (within : x ≤ s.base.physical.packing.Φ)
    (fits : initial ((s.layout.ffBinding kind).address ⟨j.val, opened⟩) +
      (s.base.physical.packing.bins ((s.layout.ffBinding kind).address ⟨j.val, opened⟩)).sum + x ≤
        capacity ((s.layout.ffBinding kind).address ⟨j.val, opened⟩))
    (first : ∀ i : Fin (s.layout.methods.ff kind).state.opened, i.val < j.val →
      capacity ((s.layout.ffBinding kind).address i) < initial ((s.layout.ffBinding kind).address i) +
        (s.base.physical.packing.bins ((s.layout.ffBinding kind).address i)).sum + x) :
    FFPacking initial capacity ignored s kind where
  j := j
  x := x
  opened := opened
  nonneg := nonneg
  size := size
  lower := lower
  fits := (exact.fits ⟨j.val, opened⟩ x).mpr fits
  first i hi := (exact.rejects ⟨i.val, lt_trans hi opened⟩ x).mpr (first ⟨i.val, lt_trans hi opened⟩ hi)
  within := within
  physicalFits := fits

theorem FFPacking.exact {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFPacking initial capacity ignored s kind)
    (exact : (s.layout.ffBinding kind).Exact initial capacity) :
    (a.state.layout.ffBinding kind).Exact initial capacity := by
  cases kind <;> exact exact.after_insert a.j a.opened a.x _ _

def FFOpening.from_physical {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored} {kind : FFKind}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (exact : (s.layout.ffBinding kind).Exact initial capacity)
    (j : Fin (s.layout.methods.ff kind).n) (x : ℝ)
    (next : j.val = (s.layout.methods.ff kind).state.opened) (nonneg : 0 ≤ x)
    (size : ∀ i, i ≤ j → x ≤ (s.layout.methods.ff kind).upper i) (lower : kind.itemLower ε x)
    (bin : Fin m) (unusedNow : bin ∈ s.base.physical.pool.unused)
    (untouched : bin ∉ s.base.physical.pool.touched)
    (release : (s.layout.methods.ff kind).released j ≤ ignored bin)
    (bound : capacity bin - initial bin = (s.layout.methods.ff kind).capacity j)
    (within : x ≤ s.base.physical.packing.Φ)
    (fits : initial bin + (s.base.physical.packing.bins bin).sum + x ≤ capacity bin)
    (first : ∀ i : Fin (s.layout.methods.ff kind).state.opened,
      capacity ((s.layout.ffBinding kind).address i) < initial ((s.layout.ffBinding kind).address i) +
        (s.base.physical.packing.bins ((s.layout.ffBinding kind).address i)).sum + x)
    (active : s.base.table.active kind.tableKind = (s.layout.ffBinding kind).active)
    (enabled : kind.keep ≤ FillUpStages.activeQuota s.base.table.stage kind.tableKind)
    (inside : kind.tableKind ∉ FillUpStages.outsideKinds → bin ∈ s.base.physical.pool.special)
    (funding : StageOneFunding.State m) (funds : OpeningFunding kind s.funding funding) :
    FFOpening initial capacity ignored s kind where
  j := j
  x := x
  next := next
  nonneg := nonneg
  size := size
  lower := lower
  fits := by
    have empty : s.base.physical.packing.bins bin = [] := by
      by_contra he
      exact untouched ((h.components.1.physical.components.2.2 bin).mpr he)
    have localEmpty := (s.layout.methods.ff kind).run.shape.2.1 j next.symm.le
    rw [localEmpty, List.sum_nil]
    rw [empty, List.sum_nil] at fits
    linarith
  first i hi := by
    have opened : i.val < (s.layout.methods.ff kind).state.opened := lt_of_lt_of_eq hi next
    exact (exact.rejects ⟨i.val, opened⟩ x).mpr (first ⟨i.val, opened⟩)
  bin := bin
  unused := unusedNow
  untouched := untouched
  fresh := h.fresh_of_untouched bin untouched
  release := release
  within := within
  physicalFits := fits
  active := active
  enabled := enabled
  inside := inside
  funding := funding
  funds := funds

theorem FFOpening.exact {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored} {kind : FFKind}
    (a : FFOpening initial capacity ignored s kind)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (exact : (s.layout.ffBinding kind).Exact initial capacity)
    (bound : capacity a.bin - initial a.bin = (s.layout.methods.ff kind).capacity a.j)
    (pool : BinPool.State m) : ((a.state pool).layout.ffBinding kind).Exact initial capacity := by
  have empty : s.base.physical.packing.bins a.bin = [] := by
    by_contra he
    exact a.untouched ((h.components.1.physical.components.2.2 a.bin).mpr he)
  have next := exact.after_open a.j a.next a.bin (a.fresh (.inl kind)) a.x a.release empty bound a.method.run
  cases kind <;> exact next



end BinStretching.RuleOne.Controller
