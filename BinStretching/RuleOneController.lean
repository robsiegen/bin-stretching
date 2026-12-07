module

public import BinStretching.RuleOneEvolution
public import BinStretching.RuleOneOpening
public import BinStretching.RuleOneItems

/-!
# Rule 1 along a joint physical and method execution

The controller dispatches actual First Fit/quota transitions and physical
packing operations on the same input. A layout records physical addresses
and tracked sublists. Its local bindings are constructed by RuleOneOpening,
RuleOneItems and RuleOneTransport.

Fresh allocation, attribution of each removal to a method closure or a
stage exception, and simultaneous funding of new Stage-1 bins are explicit
step rules. Disjoint ownership, complete removal coverage and agreement
with the funding counters are proved by induction over the execution.
Neither Rule 1 nor any volume estimate is a step premise.

This is a relational controller for successful prescribed placements. Availability
and the complete bin-selection policy are supplied by the fill-up
dispatcher, separately from this Rule-1 prefix assertion.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open scoped BigOperators

inductive Allocation {m : ℕ} (before after : Family → Finset (Fin m)) : Prop
  | stable (kept : ∀ k, after k ⊆ before k)
  | openBin (kind : Family) (bin : Fin m) (fresh : ∀ k, bin ∉ before k)
      (selected : after kind ⊆ insert bin (before kind))
      (others : ∀ k, k ≠ kind → after k ⊆ before k)

theorem Allocation.preserves {m : ℕ} {before after : Family → Finset (Fin m)}
    (h : Allocation before after)
    (separate : Pairwise (fun i j => Disjoint (before i) (before j))) :
    Pairwise (fun i j => Disjoint (after i) (after j)) := by
  intro i j hij
  cases h with
  | stable kept => exact (separate hij).mono (kept i) (kept j)
  | openBin k b fresh selected others =>
    apply Finset.disjoint_left.mpr
    intro a hai haj
    by_cases hik : i = k
    · subst i
      have hjk : j ≠ k := Ne.symm hij
      have hj := others j hjk haj
      rcases Finset.mem_insert.mp (selected hai) with rfl | hi
      · exact fresh j hj
      · exact Finset.disjoint_left.mp (separate hij) hi hj
    · have hi := others i hik hai
      by_cases hjk : j = k
      · subst j
        rcases Finset.mem_insert.mp (selected haj) with rfl | hj
        · exact fresh i hi
        · exact Finset.disjoint_left.mp (separate hij) hi hj
      · exact Finset.disjoint_left.mp (separate hij) hi (others j hjk haj)

/-- A view used only to compute the promotion score; physical contents and
the pool are unchanged. The separate funding ledger supplies `extra`. -/
noncomputable def promotionView {m : ℕ} (extra : ℝ) (s : PhysicalPool.State m) : PhysicalPool.State m :=
  {s with packing := {s.packing with V := s.packing.V + extra}}

inductive Move {m : ℕ} (initial capacity : Fin m → ℝ) (ε extra : ℝ) :
    FillUpExecution.State m → List ℝ → FillUpExecution.State m → Prop
  | idle (s) : Move initial capacity ε extra s [] s
  | execute {s t items} (step : FillUpExecution.Step initial capacity ε s items t) :
      Move initial capacity ε extra s items t
  | promote (s : FillUpExecution.State m) (pool : BinPool.State m)
      (batch : BinPool.PromotionBatch
        (PhysicalPool.requestedPromotions ε (promotionView extra s.physical)) s.physical.pool pool) :
      Move initial capacity ε extra s []
        ⟨⟨s.physical.packing, pool⟩, s.table, PhysicalPool.score ε (promotionView extra s.physical) :: s.history⟩

theorem Move.physical_run {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε extra : ℝ}
    {unused special : Finset (Fin m)} {xs items : List ℝ} {s t : FillUpExecution.State m}
    (h : Move initial capacity ε extra s items t)
    (run : PhysicalPool.Run initial capacity ignored initialΦ unused special xs s.physical) :
    PhysicalPool.Run initial capacity ignored initialΦ unused special (items ++ xs) t.physical := by
  cases h with
  | idle => exact run
  | execute step => exact step.physical_run run
  | promote pool batch => exact batch.physical_run _ run

theorem Move.combined_run {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε extra : ℝ}
    {sources : Finset (Fin m)} {xs items : List ℝ} {s t : FillUpExecution.State m}
    {funding : StageOneFunding.State m} (h : Move initial capacity ε extra s items t)
    (run : CombinedCredit.Run initial capacity ignored initialΦ sources xs ⟨s.physical.packing, funding⟩) :
    CombinedCredit.Run initial capacity ignored initialΦ sources (items ++ xs) ⟨t.physical.packing, funding⟩ := by
  cases h with
  | idle => exact run
  | promote => exact run
  | execute step =>
    cases step with
    | existing b x hx hw hf hu => exact CombinedCredit.Run.pack run b x hx hw hf
    | openBin kind b x hx hw hf hu fresh next hc hk hq hi pool batch =>
      exact CombinedCredit.Run.pack run b x hx hw hf
    | immediate b x hx hw hf hu fresh pool batch => exact CombinedCredit.Run.pack run b x hx hw hf
    | promote => exact run
    | clear => exact run

theorem Move.table_run {m : ℕ} {initial capacity : Fin m → ℝ} {ε extra : ℝ}
    {s t : FillUpExecution.State m} {items : List ℝ} (h : Move initial capacity ε extra s items t)
    (before : FillUpStages.Reachable s.table) : FillUpStages.Reachable t.table := by
  cases h with
  | idle => exact before
  | execute step => exact step.table_run before
  | promote => exact before

theorem Move.tracked {m : ℕ} {initial capacity : Fin m → ℝ} {ε extra : ℝ}
    {s t : FillUpExecution.State m} {items : List ℝ} (h : Move initial capacity ε extra s items t)
    (before : PhysicalPool.Tracks s.table s.physical) : PhysicalPool.Tracks t.table t.physical := by
  cases h with
  | idle => exact before
  | execute step => exact step.tracked before
  | promote pool batch => exact PhysicalPool.Tracks.after_promotionBatch _ batch before

theorem Move.counter {m : ℕ} {initial capacity : Fin m → ℝ} {ε extra : ℝ}
    {s t : FillUpExecution.State m} {items : List ℝ} (h : Move initial capacity ε extra s items t)
    (before : (s.physical.pool.promotions : ℤ) = promotionCount s.history) :
    (t.physical.pool.promotions : ℤ) = promotionCount t.history := by
  cases h with
  | idle => exact before
  | execute step => exact step.counter before
  | promote pool batch =>
    exact PhysicalPool.promotionBatch_history ε s.history (s := promotionView extra s.physical) before batch

theorem Move.physical_steps {m : ℕ} {initial capacity : Fin m → ℝ} {ε extra : ℝ}
    {s t : FillUpExecution.State m} {items : List ℝ} (h : Move initial capacity ε extra s items t) :
    PhysicalPool.Steps initial capacity s.physical t.physical := by
  cases h with
  | idle => exact PhysicalPool.Steps.refl _
  | execute step => exact step.physical_steps
  | promote pool batch => exact batch.physical_steps _ initial capacity

theorem table_forced_mono {m : ℕ} {s t : FillUpStages.State (Fin m)} (h : FillUpStages.Step s t) :
    s.forced ⊆ t.forced := by
  cases h with
  | openBin => exact Finset.Subset.refl _
  | stageTwo => exact (Finset.subset_union_left).trans Finset.subset_union_left
  | stageThree => exact Finset.subset_union_left
  | stageFour => exact Finset.Subset.refl _

theorem Move.forced_mono {m : ℕ} {initial capacity : Fin m → ℝ} {ε extra : ℝ}
    {s t : FillUpExecution.State m} {items : List ℝ} (h : Move initial capacity ε extra s items t) :
    s.table.forced ⊆ t.table.forced := by
  cases h with
  | idle => exact Finset.Subset.refl _
  | promote => exact Finset.Subset.refl _
  | execute step =>
    cases step with
    | existing => exact Finset.Subset.refl _
    | openBin => exact Finset.Subset.refl _
    | immediate => exact Finset.Subset.refl _
    | promote => exact Finset.Subset.refl _
    | clear table kinds step active pool batch => exact table_forced_mono step

inductive FundingMove {m : ℕ} : StageOneFunding.State m → StageOneFunding.State m → Prop
  | idle (s) : FundingMove s s
  | spend {s t} (step : StageOneFunding.Step s t) : FundingMove s t

theorem FundingMove.combined_run {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ}
    {sources : Finset (Fin m)} {xs : List ℝ} {physical : CreditedPacking.State m}
    {s t : StageOneFunding.State m} (h : FundingMove s t)
    (run : CombinedCredit.Run initial capacity ignored initialΦ sources xs ⟨physical, s⟩) :
    CombinedCredit.Run initial capacity ignored initialΦ sources xs ⟨physical, t⟩ := by
  cases h with
  | idle => exact run
  | spend step => exact CombinedCredit.Run.fund run t step

structure State (m : ℕ) (ε : ℝ) (ignored : Fin m → ℝ) where
  base : FillUpExecution.State m
  funding : StageOneFunding.State m
  layout : Layout ε ignored base.physical.packing

structure Step {m : ℕ} (initial capacity ignored : Fin m → ℝ) (ε : ℝ)
    (s : State m ε ignored) (items : List ℝ) (t : State m ε ignored) : Prop where
  physical : Move initial capacity ε (t.funding.spent.card : ℝ) s.base items t.base
  method : Evolution s.layout.methods items t.layout.methods
  funding : FundingMove s.funding t.funding
  allocation : Allocation s.layout.owned t.layout.owned
  closed : ∀ k, s.layout.closed k ⊆ t.layout.closed k
  removals : t.base.physical.pool.closedSpecial ∪ t.base.physical.pool.closedOutside ⊆
    ((s.base.physical.pool.closedSpecial ∪ s.base.physical.pool.closedOutside) ∪ t.base.table.forced) ∪
      Finset.univ.biUnion t.layout.closed
  quarters : t.funding.quarterBins + (s.layout.methods.ff .quarter).state.opened =
    s.funding.quarterBins + (t.layout.methods.ff .quarter).state.opened
  larges : t.funding.largeBins + (s.layout.methods.ff .large).state.opened =
    s.funding.largeBins + (t.layout.methods.ff .large).state.opened

inductive Run {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε : ℝ)
    (unused special sources : Finset (Fin m)) : List ℝ → State m ε ignored → Prop
  | initial (layout : Layout ε ignored (FillUpExecution.initial unused special ignored initialΦ).physical.packing)
      (empty : ∀ k, layout.owned k = ∅) :
      Run initial capacity ignored initialΦ ε unused special sources []
        ⟨FillUpExecution.initial unused special ignored initialΦ, StageOneFunding.initial sources, layout⟩
  | next {xs items s t} (previous : Run initial capacity ignored initialΦ ε unused special sources xs s)
      (step : Step initial capacity ignored ε s items t) :
      Run initial capacity ignored initialΦ ε unused special sources (items ++ xs) t

structure Operational {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ : ℝ)
    (unused special : Finset (Fin m)) (xs : List ℝ) (s : FillUpExecution.State m) : Prop where
  physical : PhysicalPool.Run initial capacity ignored initialΦ unused special xs s.physical
  table : FillUpStages.Reachable s.table
  tracked : PhysicalPool.Tracks s.table s.physical
  counter : (s.physical.pool.promotions : ℤ) = promotionCount s.history

theorem Run.components {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s) :
    Operational initial capacity ignored initialΦ unused special xs s.base ∧
      CombinedCredit.Run initial capacity ignored initialΦ sources xs ⟨s.base.physical.packing, s.funding⟩ := by
  induction h with
  | initial => exact ⟨⟨PhysicalPool.Run.initial, FillUpStages.Reachable.initial,
      PhysicalPool.Tracks.initial unused special ignored initialΦ, rfl⟩, CombinedCredit.Run.initial⟩
  | next previous step ih =>
    exact ⟨⟨step.physical.physical_run ih.1.physical, step.physical.table_run ih.1.table,
      step.physical.tracked ih.1.tracked, step.physical.counter ih.1.counter⟩,
      step.funding.combined_run (step.physical.combined_run ih.2)⟩

def Valid {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : Prop :=
  Pairwise (fun i j => Disjoint (s.layout.owned i) (s.layout.owned j)) ∧
    (s.base.physical.pool.closedSpecial ∪ s.base.physical.pool.closedOutside ⊆
      s.base.table.forced ∪ Finset.univ.biUnion s.layout.closed) ∧
    s.funding.quarterBins = (s.layout.methods.ff .quarter).state.opened ∧
    s.funding.largeBins = (s.layout.methods.ff .large).state.opened

theorem Step.preserves {m : ℕ} {initial capacity ignored : Fin m → ℝ} {ε : ℝ}
    {s t : State m ε ignored} {items : List ℝ} (h : Step initial capacity ignored ε s items t)
    (old : Valid s) : Valid t := by
  refine ⟨h.allocation.preserves old.1, ?_, ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_union.mp (h.removals hb) with past | ordinary
    · rcases Finset.mem_union.mp past with past | forced
      · rcases Finset.mem_union.mp (old.2.1 past) with forced | ordinary
        · exact Finset.mem_union_left _ (h.physical.forced_mono forced)
        · obtain ⟨k, hk, hb⟩ := Finset.mem_biUnion.mp ordinary
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, h.closed k hb⟩)
      · exact Finset.mem_union_left _ forced
    · exact Finset.mem_union_right _ ordinary
  · have := h.quarters
    rw [old.2.2.1] at this
    omega
  · have := h.larges
    rw [old.2.2.2] at this
    omega

theorem Run.valid {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s) : Valid s := by
  induction h with
  | initial layout empty =>
    have hf (k : FFKind) : (layout.methods.ff k).state.opened = 0 := by
      have he := congrArg Finset.card (empty (.inl k))
      simpa [Layout.owned, FFBinding.owned] using he
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      change Disjoint (layout.owned i) (layout.owned j)
      simp [empty]
    · simp [FillUpExecution.initial, PhysicalPool.initial, BinPool.initial]
    · exact (hf .quarter).symm
    · exact (hf .large).symm
  | next previous step ih => exact step.preserves ih

def Run.prefix {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s) :
    Prefix ε ignored s.base.physical s.base.table s.funding where
  toLayout := s.layout
  fundedQuarter := h.valid.2.2.1
  fundedLarge := h.valid.2.2.2
  separate := h.valid.1
  coverage := h.valid.2.1

/-- Rule 1 is a consequence of the joint execution, not a required
certificate on each newly reachable state. -/
theorem Run.rule_one {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (hε : Admissible ε) (hi : ∀ i, 0 ≤ ignored i) :
    (9 - ε) * ((s.base.physical.pool.removedSpecial : ℝ) + (s.base.physical.pool.removedOutside : ℝ) - 4) ≤
      CombinedCredit.volume ⟨s.base.physical.packing, s.funding⟩ ∧
      (PhysicalPool.halfFull s.base.physical).card ≤ 8 := by
  have inv := h.components.1
  exact h.prefix.rule_one hε h.components.2 inv.physical.components.2.1 inv.table inv.tracked hi


end BinStretching.RuleOne.Controller
