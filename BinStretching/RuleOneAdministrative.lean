module

public import BinStretching.FundedHistory
public import BinStretching.RuleOneLayouts

/-! # Stage clearing, final source releases, and retained-method insertions -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

def State.cleared {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored)
    (table : FillUpStages.State (Fin m)) (pool : BinPool.State m) : State m ε ignored :=
  ⟨⟨⟨s.base.physical.packing, pool⟩, table, s.base.history⟩, s.funding, s.layout⟩

theorem Step.clear {m : ℕ} {initial capacity ignored : Fin m → ℝ} {ε : ℝ}
    (s : State m ε ignored) (table : FillUpStages.State (Fin m)) (kinds : Finset FillUpStages.Kind)
    (tableStep : FillUpStages.Step s.base.table table)
    (active : table.active = FillUpStages.clearActive s.base.table.active kinds)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (kinds.biUnion s.base.table.active) s.base.physical.pool pool)
    (forced : kinds.biUnion s.base.table.active ⊆ table.forced) :
    Step initial capacity ignored ε s [] (s.cleared table pool) := by
  refine ⟨Move.execute (FillUpExecution.Step.clear s.base table kinds tableStep active pool batch),
    Evolution.administrative _, FundingMove.idle _, Allocation.stable (fun _ => Finset.Subset.refl _),
    (fun _ => Finset.Subset.refl _), ?_, rfl, rfl⟩
  change pool.closedSpecial ∪ pool.closedOutside ⊆ _
  rw [batch_histories batch]
  exact (Finset.union_subset_union (Finset.Subset.refl _) forced).trans Finset.subset_union_left

theorem CertifiedRun.clear {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (table : FillUpStages.State (Fin m)) (kinds : Finset FillUpStages.Kind)
    (tableStep : FillUpStages.Step s.base.table table)
    (active : table.active = FillUpStages.clearActive s.base.table.active kinds)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (kinds.biUnion s.base.table.active) s.base.physical.pool pool)
    (forced : kinds.biUnion s.base.table.active ⊆ table.forced)
    (outside : pool.closedOutside \ s.base.physical.pool.closedOutside ⊆ table.forcedOutside) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources xs (s.cleared table pool) := by
  apply CertifiedRun.next h (Step.clear s table kinds tableStep active pool batch forced)
  intro i hi hn
  exact False.elim (hn (outside hi))



theorem CertifiedRun.stage_four {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (stage : s.base.table.stage = .three) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources xs
      (s.cleared (FillUpStages.toFour s.base.table) s.base.physical.pool) := by
  apply h.clear _ ∅ (FillUpStages.toFour_step s.base.table stage)
    (by ext k; simp [FillUpStages.toFour, FillUpStages.clearActive]) _
    (by simpa using BinPool.RemovalBatch.nil s.base.physical.pool) (by simp) (by simp)

def State.finishedFunding {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : State m ε ignored :=
  {s with funding := StageOneFunding.finish s.funding}

theorem Step.finish_funding {m : ℕ} {initial capacity ignored : Fin m → ℝ} {ε : ℝ}
    (s : State m ε ignored) (running : s.funding.finished = false) (short : s.funding.available.card < 3) :
    Step initial capacity ignored ε s [] s.finishedFunding := by
  exact ⟨Move.idle _, Evolution.administrative _,
    FundingMove.spend (StageOneFunding.Step.finish s.funding running short),
    Allocation.stable (fun _ => Finset.Subset.refl _), (fun _ => Finset.Subset.refl _),
    Finset.subset_union_left.trans Finset.subset_union_left, rfl, rfl⟩

theorem CertifiedRun.finish_funding {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (running : s.funding.finished = false) (short : s.funding.available.card < 3) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s.finishedFunding := by
  apply CertifiedRun.next h (Step.finish_funding s running short)
  intro i hi
  change i ∈ s.base.physical.pool.closedOutside \ s.base.physical.pool.closedOutside at hi
  simp at hi

end BinStretching.RuleOne.Controller
