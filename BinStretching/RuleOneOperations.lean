module

public import BinStretching.RuleOneReplanning
public import BinStretching.InitialCreditAllocation
public import BinStretching.RuleOneOwnership

/-!
# Executions built from concrete packing operations

Operation constructors expose actual insertions, local method choices,
funding and removal/promotion batches. They do not ask for a volume
estimate, an outside closure certificate, or a proposed final layout.
Those facts and the active quota bindings follow by induction.

The caller still chooses eligible bins and item types. This is the
operation-level execution interface, not the complete routing algorithm
or the derivation of its starting-phase conditions.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

inductive Operation {m : ℕ} (initial capacity ignored : Fin m → ℝ) (ε : ℝ) :
    State m ε ignored → List ℝ → State m ε ignored → Type
  | replan (s : State m ε ignored) (kind : FFKind) (plan : (s.layout.methods.ff kind).Replan) :
      Operation initial capacity ignored ε s [] (s.replanned kind plan)
  | ffPack {s kind} (a : FFPacking initial capacity ignored s kind) :
      Operation initial capacity ignored ε s [a.x] a.state
  | ffOpen {s kind} (a : FFOpening initial capacity ignored s kind)
      (choice : kind = .quarterMinus → a.bin ∉ s.base.physical.pool.special → a.j.val % 4 = 3)
      (pool : BinPool.State m)
      (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ a.binding.active)
        (BinPool.touch s.base.physical.pool a.bin) pool) :
      Operation initial capacity ignored ε s [a.x] (a.state pool)
  | mixed {s kind} (a : MixedInsertion initial capacity ignored s kind) :
      Operation initial capacity ignored ε s [a.x] a.state
  | retained (s : State m ε ignored) (b : Fin m) (x : ℝ) (nonneg : 0 ≤ x)
      (within : x ≤ s.base.physical.packing.Φ)
      (fits : initial b + (s.base.physical.packing.bins b).sum + x ≤ capacity b)
      (removed : b ∉ s.base.physical.pool.unused) :
      Operation initial capacity ignored ε s [x] (s.retained b x nonneg within fits)
  | hardPack {s kind} (a : HardPacking initial capacity ignored s kind) :
      Operation initial capacity ignored ε s [a.x] a.state
  | hardStart {s kind} (a : HardStart initial capacity ignored s kind) :
      Operation initial capacity ignored ε s [a.x] a.state
  | hardAdvance {s kind} (a : HardAdvance initial capacity ignored s kind)
      (pool : BinPool.State m)
      (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ {a.bin})
        (BinPool.touch s.base.physical.pool a.bin) pool) :
      Operation initial capacity ignored ε s [a.x] (a.state pool)
  | immediate {s} (a : ImmediateOpening initial capacity ignored s)
      (pool : BinPool.State m)
      (batch : BinPool.RemovalBatch {a.bin} (BinPool.touch s.base.physical.pool a.bin) pool) :
      Operation initial capacity ignored ε s [a.x] (a.state pool)
  | promote (s : State m ε ignored) (pool : BinPool.State m)
      (batch : BinPool.PromotionBatch s.requested s.base.physical.pool pool) :
      Operation initial capacity ignored ε s [] (s.promoted pool)
  | stageTwo (s : State m ε ignored) (stage : s.base.table.stage = .one) (pool : BinPool.State m)
      (batch : BinPool.RemovalBatch (s.base.table.active .quarter ∪ s.base.table.active .large)
        s.base.physical.pool pool) :
      Operation initial capacity ignored ε s [] (s.cleared (FillUpStages.toTwo s.base.table) pool)
  | stageThree (s : State m ε ignored) (stage : s.base.table.stage = .two) (pool : BinPool.State m)
      (batch : BinPool.RemovalBatch (s.base.table.active .largePlus) s.base.physical.pool pool) :
      Operation initial capacity ignored ε s []
        (s.cleared (FillUpStages.toThree s.base.table s.base.physical.pool.special) pool)
  | stageFour (s : State m ε ignored) (stage : s.base.table.stage = .three) :
      Operation initial capacity ignored ε s [] (s.cleared (FillUpStages.toFour s.base.table) s.base.physical.pool)
  | finishFunding (s : State m ε ignored) (running : s.funding.finished = false)
      (short : s.funding.available.card < 3) :
      Operation initial capacity ignored ε s [] s.finishedFunding

theorem Operation.preserves {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs items : List ℝ} {s t : State m ε ignored}
    (operation : Operation initial capacity ignored ε s items t)
    (before : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (bindings : QuotaBindings s) (roles : QuarterMinusRoles s) (hε : Admissible ε) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources (items ++ xs) t ∧
      QuotaBindings t ∧ QuarterMinusRoles t := by
  have inv := before.invariants.1.components.1
  cases operation with
  | replan kind plan => exact ⟨before.replan kind plan, bindings.after_replan kind plan, roles.after_replan kind plan⟩
  | ffPack a => exact ⟨a.execute before, bindings.after_ffPacking before.invariants.1 a, roles.after_ffPacking a⟩
  | ffOpen a choice pool batch =>
    exact ⟨a.certified_from_roles before hε roles pool batch,
      bindings.after_ffOpening inv.tracked a pool batch, a.preserves_roles inv.tracked roles choice pool batch⟩
  | mixed a => exact ⟨a.execute before, bindings.after_mixed before.invariants.1 a, roles.after_mixed a⟩
  | retained b x nonneg within fits removed =>
    exact ⟨before.retained b x nonneg within fits removed,
      bindings.after_retained inv.tracked b x nonneg within fits removed,
      roles.after_retained b x nonneg within fits⟩
  | hardPack a =>
    exact ⟨a.execute before, bindings.after_hardPacking before.invariants.1 a, roles.after_hardPacking a⟩
  | hardStart a => exact ⟨a.execute before, bindings.after_hardStart a, roles.after_hardStart a⟩
  | hardAdvance a pool batch =>
    exact ⟨a.certified_step before pool batch, bindings.after_hardAdvance inv.tracked a pool batch,
      roles.after_hardAdvance inv.tracked a pool batch⟩
  | immediate a pool batch =>
    exact ⟨a.certified_step before pool batch, bindings.after_immediate a pool batch,
      roles.after_immediate inv.tracked a pool batch⟩
  | promote pool batch =>
    exact ⟨before.promote batch, bindings.after_promotions inv.tracked batch, roles.after_promotions inv.tracked batch⟩
  | stageTwo stage pool batch =>
    have he : ({FillUpStages.Kind.quarter, .large} : Finset FillUpStages.Kind).biUnion s.base.table.active =
        s.base.table.active .quarter ∪ s.base.table.active .large := by ext i; simp
    exact ⟨before.stage_two_batch stage pool batch,
      bindings.after_clear inv.tracked {.quarter, .large} _ rfl (he ▸ batch),
      roles.after_clear inv.tracked {.quarter, .large} (by decide) _ rfl (he ▸ batch)⟩
  | stageThree stage pool batch =>
    have he : ({FillUpStages.Kind.largePlus} : Finset FillUpStages.Kind).biUnion s.base.table.active =
        s.base.table.active .largePlus := by ext i; simp
    exact ⟨before.stage_three_batch stage pool batch,
      bindings.after_clear inv.tracked {.largePlus} _ rfl (he ▸ batch),
      roles.after_clear inv.tracked {.largePlus} (by decide) _ rfl (he ▸ batch)⟩
  | stageFour stage =>
    have active : (FillUpStages.toFour s.base.table).active = FillUpStages.clearActive s.base.table.active ∅ :=
      by ext k; simp [FillUpStages.toFour, FillUpStages.clearActive]
    have batch : BinPool.RemovalBatch ((∅ : Finset FillUpStages.Kind).biUnion s.base.table.active)
        s.base.physical.pool s.base.physical.pool := by simpa using BinPool.RemovalBatch.nil s.base.physical.pool
    exact ⟨before.stage_four stage, bindings.after_clear inv.tracked ∅ _ active batch,
      roles.after_clear inv.tracked ∅ (by simp) _ active batch⟩
  | finishFunding running short =>
    exact ⟨before.finish_funding running short, bindings.after_finish_funding, roles.after_finish_funding⟩

inductive MethodRun {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε : ℝ)
    (unused special sources : Finset (Fin m)) : List ℝ → State m ε ignored → Prop
  | initial (layout : Layout ε ignored (FillUpExecution.initial unused special ignored initialΦ).physical.packing)
      (empty : ∀ k, layout.owned k = ∅) :
      MethodRun initial capacity ignored initialΦ ε unused special sources []
        ⟨FillUpExecution.initial unused special ignored initialΦ, StageOneFunding.initial sources, layout⟩
  | next {xs items s t}
      (previous : MethodRun initial capacity ignored initialΦ ε unused special sources xs s)
      (operation : Operation initial capacity ignored ε s items t) :
      MethodRun initial capacity ignored initialΦ ε unused special sources (items ++ xs) t

theorem MethodRun.invariants {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s ∧
      QuotaBindings s ∧ QuarterMinusRoles s := by
  induction h with
  | initial layout empty =>
    exact ⟨CertifiedRun.initial layout empty, QuotaBindings.empty (by intro k; rfl), QuarterMinusRoles.empty _ rfl⟩
  | next previous operation ih => exact operation.preserves ih.1 ih.2.1 ih.2.2 hε

end BinStretching.RuleOne.Controller
