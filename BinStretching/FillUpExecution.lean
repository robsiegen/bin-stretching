module

public import BinStretching.TrackedPacking
public import BinStretching.PhysicalStages
public import BinStretching.PhysicalReserve
public import BinStretching.TrackedIntervals

/-!
# A joint execution model for the fill-up bookkeeping operations

Physical insertion, active-bin replacement, immediate removals, ordered
Rule 3 promotions, and stage clearing are executed together. Every
reachable state has a correct active table and an exact promotion counter.
Packing choices and their capacity certificates are inputs to this model;
the fill-up dispatcher supplies the choice and quota policy.
-/

@[expose] public section

namespace BinStretching.FillUpExecution

structure State (m : ℕ) where
  physical : PhysicalPool.State m
  table : FillUpStages.State (Fin m)
  history : List ℝ

def initial {m : ℕ} (unused special : Finset (Fin m)) (ignored : Fin m → ℝ) (initialΦ : ℝ) : State m :=
  ⟨PhysicalPool.initial unused special ignored initialΦ, ⟨.one, fun _ => ∅, ∅, ∅⟩, []⟩

noncomputable def packed {m : ℕ} (s : State m) (b : Fin m) (x : ℝ) (pool : BinPool.State m)
    (table : FillUpStages.State (Fin m)) : State m :=
  ⟨⟨CreditedPacking.put s.physical.packing b x, pool⟩, table, s.history⟩

inductive Step {m : ℕ} (initial capacity : Fin m → ℝ) (ε : ℝ) : State m → List ℝ → State m → Prop
  | existing (s : State m) (b : Fin m) (x : ℝ)
      (nonneg : 0 ≤ x) (within : x ≤ s.physical.packing.Φ)
      (fits : initial b + (s.physical.packing.bins b).sum + x ≤ capacity b)
      (used : b ∈ s.physical.pool.touched ∨ b ∉ s.physical.pool.unused) :
      Step initial capacity ε s [x] (packed s b x (BinPool.touch s.physical.pool b) s.table)
  | openBin (s : State m) (kind : FillUpStages.Kind) (b : Fin m) (x : ℝ)
      (nonneg : 0 ≤ x) (within : x ≤ s.physical.packing.Φ)
      (fits : initial b + (s.physical.packing.bins b).sum + x ≤ capacity b)
      (unused : b ∈ s.physical.pool.unused) (fresh : b ∉ s.physical.pool.touched)
      (next : Finset (Fin m)) (contains : b ∈ next) (kept : next ⊆ insert b (s.table.active kind))
      (quota : next.card ≤ FillUpStages.activeQuota s.table.stage kind)
      (inside : kind ∉ FillUpStages.outsideKinds → b ∈ s.physical.pool.special)
      (pool : BinPool.State m)
      (batch : BinPool.RemovalBatch (s.table.active kind \ next) (BinPool.touch s.physical.pool b) pool) :
      Step initial capacity ε s [x]
        (packed s b x pool {s.table with active := Function.update s.table.active kind next})
  | immediate (s : State m) (b : Fin m) (x : ℝ)
      (nonneg : 0 ≤ x) (within : x ≤ s.physical.packing.Φ)
      (fits : initial b + (s.physical.packing.bins b).sum + x ≤ capacity b)
      (unused : b ∈ s.physical.pool.unused) (fresh : b ∉ s.physical.pool.touched)
      (pool : BinPool.State m) (batch : BinPool.RemovalBatch {b} (BinPool.touch s.physical.pool b) pool) :
      Step initial capacity ε s [x] (packed s b x pool s.table)
  | promote (s : State m) (pool : BinPool.State m)
      (batch : BinPool.PromotionBatch (PhysicalPool.requestedPromotions ε s.physical) s.physical.pool pool) :
      Step initial capacity ε s []
        ⟨⟨s.physical.packing, pool⟩, s.table, PhysicalPool.score ε s.physical :: s.history⟩
  | clear (s : State m) (table : FillUpStages.State (Fin m)) (kinds : Finset FillUpStages.Kind)
      (tableStep : FillUpStages.Step s.table table)
      (active : table.active = FillUpStages.clearActive s.table.active kinds)
      (pool : BinPool.State m) (batch : BinPool.RemovalBatch (kinds.biUnion s.table.active) s.physical.pool pool) :
      Step initial capacity ε s [] ⟨⟨s.physical.packing, pool⟩, table, s.history⟩

theorem Step.physical_steps {m : ℕ} {initial capacity : Fin m → ℝ} {ε : ℝ}
    {s t : State m} {items : List ℝ} (h : Step initial capacity ε s items t) :
    PhysicalPool.Steps initial capacity s.physical t.physical := by
  cases h with
  | existing b x hx hw hf hu =>
    exact PhysicalPool.Steps.next (PhysicalPool.Steps.refl _) (PhysicalPool.Step.pack _ b x hx hw hf)
  | openBin kind b x hx hw hf hu fresh next hc hk hq hi pool batch =>
    exact (PhysicalPool.Steps.next (PhysicalPool.Steps.refl _)
      (PhysicalPool.Step.pack _ b x hx hw hf)).trans (batch.physical_steps _ initial capacity)
  | immediate b x hx hw hf hu fresh pool batch =>
    exact (PhysicalPool.Steps.next (PhysicalPool.Steps.refl _)
      (PhysicalPool.Step.pack _ b x hx hw hf)).trans (batch.physical_steps _ initial capacity)
  | promote pool batch => exact batch.physical_steps _ initial capacity
  | clear table kinds step active pool batch => exact batch.physical_steps _ initial capacity

theorem Step.physical_run {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special : Finset (Fin m)} {xs items : List ℝ} {s t : State m}
    (h : Step initial capacity ε s items t)
    (hr : PhysicalPool.Run initial capacity ignored initialΦ unused special xs s.physical) :
    PhysicalPool.Run initial capacity ignored initialΦ unused special (items ++ xs) t.physical := by
  cases h with
  | existing b x hx hw hf hu => exact PhysicalPool.Run.step hr (PhysicalPool.Step.pack _ b x hx hw hf)
  | openBin kind b x hx hw hf hu fresh next hc hk hq hi pool batch =>
    exact batch.physical_run _ (PhysicalPool.Run.step hr (PhysicalPool.Step.pack _ b x hx hw hf))
  | immediate b x hx hw hf hu fresh pool batch =>
    exact batch.physical_run _ (PhysicalPool.Run.step hr (PhysicalPool.Step.pack _ b x hx hw hf))
  | promote pool batch => exact batch.physical_run _ hr
  | clear table kinds step active pool batch => exact batch.physical_run _ hr

theorem Step.table_run {m : ℕ} {initial capacity : Fin m → ℝ} {ε : ℝ}
    {s t : State m} {items : List ℝ} (h : Step initial capacity ε s items t)
    (hr : FillUpStages.Reachable s.table) : FillUpStages.Reachable t.table := by
  cases h with
  | existing => exact hr
  | openBin kind b x hx hw hf hu fresh next hc hk hq hi pool batch =>
    exact FillUpStages.Reachable.step hr (FillUpStages.Step.openBin _ kind b next hc hk hq)
  | immediate => exact hr
  | promote => exact hr
  | clear table kinds step active pool batch => exact FillUpStages.Reachable.step hr step

theorem Step.tracked {m : ℕ} {initial capacity : Fin m → ℝ} {ε : ℝ}
    {s t : State m} {items : List ℝ} (h : Step initial capacity ε s items t)
    (hr : PhysicalPool.Tracks s.table s.physical) : PhysicalPool.Tracks t.table t.physical := by
  cases h with
  | existing b x hx hw hf hu => exact hr.after_existing b x hu
  | openBin kind b x hx hw hf hu fresh next hc hk hq hi pool batch =>
    exact hr.after_open kind b x next hu fresh hc hk hi batch
  | immediate b x hx hw hf hu fresh pool batch => exact hr.after_immediate b x hu fresh batch
  | promote pool batch => exact PhysicalPool.Tracks.after_promotionBatch _ batch hr
  | clear table kinds step active pool batch =>
    apply PhysicalPool.Tracks.after_remove s.physical.packing hr batch
    exact active.trans (FillUpStages.clearActive_eq_remove s.table.active hr.separate kinds)

theorem Step.counter {m : ℕ} {initial capacity : Fin m → ℝ} {ε : ℝ}
    {s t : State m} {items : List ℝ} (h : Step initial capacity ε s items t)
    (hp : (s.physical.pool.promotions : ℤ) = promotionCount s.history) :
    (t.physical.pool.promotions : ℤ) = promotionCount t.history := by
  cases h with
  | existing => exact hp
  | openBin kind b x hx hw hf hu fresh next hc hk hq hi pool batch =>
    change (pool.promotions : ℤ) = promotionCount s.history
    rw [batch.promotions]
    exact hp
  | immediate b x hx hw hf hu fresh pool batch =>
    change (pool.promotions : ℤ) = promotionCount s.history
    rw [batch.promotions]
    exact hp
  | promote pool batch => exact PhysicalPool.promotionBatch_history ε s.history hp batch
  | clear table kinds step active pool batch =>
    change (pool.promotions : ℤ) = promotionCount s.history
    rw [batch.promotions]
    exact hp

theorem Step.history_cases {m : ℕ} {initial capacity : Fin m → ℝ} {ε : ℝ}
    {s t : State m} {items : List ℝ} (h : Step initial capacity ε s items t)
    {v : ℝ} (hv : v ∈ t.history) : v ∈ s.history ∨ v = PhysicalPool.score ε s.physical := by
  cases h with
  | existing => exact Or.inl hv
  | openBin => exact Or.inl hv
  | immediate => exact Or.inl hv
  | promote => exact (List.mem_cons.mp hv).symm
  | clear => exact Or.inl hv

inductive Run {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε : ℝ)
    (unused special : Finset (Fin m)) : List ℝ → State m → Prop
  | initial : Run initial capacity ignored initialΦ ε unused special []
      (FillUpExecution.initial unused special ignored initialΦ)
  | step {xs items s t} (previous : Run initial capacity ignored initialΦ ε unused special xs s)
      (next : Step initial capacity ε s items t) :
      Run initial capacity ignored initialΦ ε unused special (items ++ xs) t

end BinStretching.FillUpExecution
