module

public import BinStretching.RuleOneMethods
public import BinStretching.RuleOneAccounting
public import BinStretching.FillUpExecution

/-!
# Rule 1 from the prescribed method traces bound to physical bins

The assumptions describe successful runs of the actual methods, their
physical bin identities, and the prescribed removal coverage. In particular
there is no assumed average-volume estimate or per-method volume estimate.
All volume inequalities are derived, including partial groups, mixed-bin
insertions, first-use releases and one-use Stage-1 funding.

RuleOneController derives the global ownership, removal coverage and
funding identities along executions of the method steps. This module is
its physical prefix interface; arbitrary packing steps do not satisfy it.
-/

@[expose] public section

namespace BinStretching.RuleOne

open scoped BigOperators

def FFBinding.closureAddress {m n keep : ℕ} {capacity upper : Fin n → ℝ}
    {s : OrderedFirstFit.State n} {run : OrderedFirstFit.Run keep capacity upper s}
    {released : Fin n → ℝ} {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (b : FFBinding run released ignored physical) : Fin (s.opened - keep) ↪ Fin m where
  toFun i := b.address ⟨i.val, i.isLt.trans_le (Nat.sub_le _ _)⟩
  inj' := by
    intro i j he
    exact Fin.ext (congrArg (fun x : Fin s.opened => x.val) (b.address.injective he))

structure Layout {m : ℕ} (ε : ℝ) (ignored : Fin m → ℝ)
    (packing : CreditedPacking.State m) where
  methods : Methods ε
  ffBinding : ∀ k, FFBinding (methods.ff k).run (methods.ff k).released ignored packing
  hardOwned : HardKind → Finset (Fin m)
  hardBinding : ∀ k, ItemBinding (methods.hard k).items (hardOwned k) packing
  hardClosed : ∀ k, Fin (methods.hard k).removed ↪ Fin m
  hardClosed_owned : ∀ k i, hardClosed k i ∈ hardOwned k
  immediateAddress : Fin methods.immediate.length ↪ Fin m
  immediateBinding : ItemBinding methods.immediate (Finset.univ.map immediateAddress) packing

def Layout.owned {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} {packing : CreditedPacking.State m}
    (p : Layout ε ignored packing) : Family → Finset (Fin m)
  | .inl k => (p.ffBinding k).owned
  | .inr (.inl k) => p.hardOwned k
  | .inr (.inr _) => Finset.univ.map p.immediateAddress

def Layout.closed {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} {packing : CreditedPacking.State m}
    (p : Layout ε ignored packing) : Family → Finset (Fin m)
  | .inl k => Finset.univ.map (p.ffBinding k).closureAddress
  | .inr (.inl k) => Finset.univ.map (p.hardClosed k)
  | .inr (.inr _) => Finset.univ.map p.immediateAddress

structure Prefix {m : ℕ} (ε : ℝ) (ignored : Fin m → ℝ)
    (physical : PhysicalPool.State m) (table : FillUpStages.State (Fin m))
    (funding : StageOneFunding.State m) extends Layout ε ignored physical.packing where
  fundedQuarter : funding.quarterBins = (methods.ff .quarter).state.opened
  fundedLarge : funding.largeBins = (methods.ff .large).state.opened
  separate : Pairwise (fun (i j : Family) => Disjoint
    ((match i with
      | .inl k => (ffBinding k).owned
      | .inr (.inl k) => hardOwned k
      | .inr (.inr _) => Finset.univ.map immediateAddress) : Finset (Fin m))
    (match j with
      | .inl k => (ffBinding k).owned
      | .inr (.inl k) => hardOwned k
      | .inr (.inr _) => Finset.univ.map immediateAddress))
  coverage : physical.pool.closedSpecial ∪ physical.pool.closedOutside ⊆ table.forced ∪
    Finset.univ.biUnion (fun i : Family => match i with
      | .inl k => Finset.univ.map (ffBinding k).closureAddress
      | .inr (.inl k) => Finset.univ.map (hardClosed k)
      | .inr (.inr _) => Finset.univ.map immediateAddress)

def Prefix.owned {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {physical : PhysicalPool.State m} {table : FillUpStages.State (Fin m)}
    {funding : StageOneFunding.State m} (p : Prefix ε ignored physical table funding) :
    Family → Finset (Fin m)
  | .inl k => (p.ffBinding k).owned
  | .inr (.inl k) => p.hardOwned k
  | .inr (.inr _) => Finset.univ.map p.immediateAddress

def Prefix.closed {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {physical : PhysicalPool.State m} {table : FillUpStages.State (Fin m)}
    {funding : StageOneFunding.State m} (p : Prefix ε ignored physical table funding) :
    Family → Finset (Fin m)
  | .inl k => Finset.univ.map (p.ffBinding k).closureAddress
  | .inr (.inl k) => Finset.univ.map (p.hardClosed k)
  | .inr (.inr _) => Finset.univ.map p.immediateAddress

theorem Prefix.closed_card {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {physical : PhysicalPool.State m} {table : FillUpStages.State (Fin m)}
    {funding : StageOneFunding.State m} (p : Prefix ε ignored physical table funding) (k : Family) :
    (p.closed k).card = p.methods.removed k := by
  rcases k with k | (k | k) <;> simp [Prefix.closed, Methods.removed, FFMethod.removed]

theorem Prefix.volume_le {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ}
    {physical : PhysicalPool.State m} {table : FillUpStages.State (Fin m)}
    {funding : StageOneFunding.State m} {xs : List ℝ}
    (p : Prefix ε ignored physical table funding)
    (run : CreditedPacking.Run initial capacity ignored initialΦ xs physical.packing)
    (hi : ∀ i, 0 ≤ ignored i) : (∑ k, p.methods.volume k) ≤ physical.packing.V := by
  have localBound : ∀ k, p.methods.volume k ≤ ∑ i ∈ p.owned k, CreditedPacking.binCredit ignored physical.packing i := by
    intro k
    rcases k with k | (k | k)
    · exact (p.ffBinding k).volume_le run (p.methods.ff k).capacity_nonneg
    · exact (p.hardBinding k).volume_le run hi
    · exact p.immediateBinding.volume_le run hi
  exact (Finset.sum_le_sum (fun k _ => localBound k)).trans (disjoint_volume run hi p.owned p.separate)

/-- Rule 1: the combined credit pays for all but four removals, and at
most eight bins remain half-full. The four-removal allowance covers three
stage-change removals and the single First Fit loss. The separate funding
account is the same one used in CombinedCredit.Run. -/
theorem Prefix.rule_one {m : ℕ} {ε : ℝ} (hε : Admissible ε)
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ} {xs : List ℝ}
    {unused special sources : Finset (Fin m)}
    {physical : PhysicalPool.State m} {table : FillUpStages.State (Fin m)}
    {funding : StageOneFunding.State m}
    (p : Prefix ε ignored physical table funding)
    (run : CombinedCredit.Run initial capacity ignored initialΦ sources xs ⟨physical.packing, funding⟩)
    (pool : BinPool.Reachable unused special physical.pool)
    (stages : FillUpStages.Reachable table) (tracked : PhysicalPool.Tracks table physical)
    (hi : ∀ i, 0 ≤ ignored i) :
    (9 - ε) * ((physical.pool.removedSpecial : ℝ) + (physical.pool.removedOutside : ℝ) - 4) ≤
      CombinedCredit.volume ⟨physical.packing, funding⟩ ∧ (PhysicalPool.halfFull physical).card ≤ 8 := by
  refine ⟨?_, tracked.half_full_bound stages⟩
  have methods := Finset.sum_le_sum (s := (Finset.univ : Finset Family))
    (fun k _ => p.methods.prefix hε k)
  simp only [Finset.sum_sub_distrib,
    Finset.sum_add_distrib, familyLoss_sum, p.methods.funding_sum] at methods
  rw [← Finset.mul_sum] at methods
  have credits := run.components.2.valid.2.2.1
  dsimp at credits
  have credits' : ((p.methods.ff .quarter).state.opened : ℝ) +
      3 * ((p.methods.ff .large).state.opened : ℝ) ≤ (funding.spent.card : ℝ) := by
    rw [← p.fundedQuarter, ← p.fundedLarge]
    exact_mod_cast (show funding.quarterBins + 3 * funding.largeBins ≤ funding.spent.card by omega)
  have volume := p.volume_le run.components.1 hi
  have count := removed_count pool p.closed p.methods.removed table.forced p.coverage
    (fun k => (p.closed_card k).le)
  have count' : (physical.pool.removedSpecial : ℝ) + (physical.pool.removedOutside : ℝ) ≤
      3 + ∑ k, (p.methods.removed k : ℝ) := by
    have hn : physical.pool.removedSpecial + physical.pool.removedOutside ≤
        3 + ∑ k, p.methods.removed k := by have := stages.stage_exceptions.1; omega
    exact_mod_cast hn
  have countMul := mul_le_mul_of_nonneg_left count' (show 0 ≤ 9 - ε by linarith [hε.2])
  change _ ≤ physical.packing.V + (funding.spent.card : ℝ)
  nlinarith [hε.1, hε.2]

end BinStretching.RuleOne
