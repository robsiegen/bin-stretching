module

public import BinStretching.RuleOneOperations

/-!
# Exact physical First Fit bindings along an operation-level execution

All First Fit methods retain exact physical contents while their
rejection tests are needed. The Stage-1 quarter trace may be retained
after that stage. Stage-1 large bins use their separate comparison
capacity and need only the weaker volume binding.

The two extra local choices are a correct physical capacity on opening,
and routing an insertion into an observed First Fit bin through the
mixed-insertion operation rather than silently retaining its trace.
-/

@[expose] public section

namespace BinStretching.RuleOne

def FFKind.observed (kind : FFKind) (stage : FillUpStages.Stage) : Prop :=
  kind ≠ .large ∧ (kind = .quarter → stage = .one)

namespace Controller

def ExactBindings {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (s : State m ε ignored) : Prop :=
  ∀ kind, kind.observed s.base.table.stage → (s.layout.ffBinding kind).Exact initial capacity

def FFOpening.CapacityChoice {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFOpening initial capacity ignored s kind) : Prop :=
  kind ≠ .large → capacity a.bin - initial a.bin = (s.layout.methods.ff kind).capacity a.j

def Operation.PhysicalChoices {m : ℕ} {initial capacity ignored : Fin m → ℝ} {ε : ℝ}
    {s t : State m ε ignored} {items : List ℝ} (operation : Operation initial capacity ignored ε s items t) : Prop :=
  match operation with
  | .ffOpen a _ _ _ => a.CapacityChoice
  | .retained _ b _ _ _ _ _ => ∀ kind, kind.observed s.base.table.stage → b ∉ s.layout.owned (.inl kind)
  | _ => True

section

variable {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}

theorem ExactBindings.empty (empty : ∀ kind, (s.layout.methods.ff kind).state.opened = 0) :
    ExactBindings initial capacity s :=
  fun kind _ => (s.layout.ffBinding kind).exact_empty (empty kind)

theorem ExactBindings.after_ffPacking (bindings : ExactBindings initial capacity s)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    {other : FFKind} (a : FFPacking initial capacity ignored s other) : ExactBindings initial capacity a.state := by
  intro kind observed
  by_cases same : kind = other
  · subst kind
    exact a.exact (bindings other observed)
  · exact a.other_exact h kind same (bindings kind observed)

theorem ExactBindings.after_mixed (bindings : ExactBindings initial capacity s)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    {other : FFKind} (a : MixedInsertion initial capacity ignored s other) : ExactBindings initial capacity a.state := by
  intro kind observed
  by_cases same : kind = other
  · subst kind
    exact a.exact (bindings other observed)
  · exact a.other_exact h kind same (bindings kind observed)

theorem ExactBindings.after_ffOpening (bindings : ExactBindings initial capacity s)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    {other : FFKind} (a : FFOpening initial capacity ignored s other)
    (choice : a.CapacityChoice) (pool : BinPool.State m) : ExactBindings initial capacity (a.state pool) := by
  intro kind observed
  by_cases same : kind = other
  · subst kind
    exact a.exact h (bindings other observed) (choice observed.1) pool
  · exact a.other_exact kind same (bindings kind observed) pool

theorem Operation.observed_mono {t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t) (kind : FFKind)
    (observed : kind.observed t.base.table.stage) : kind.observed s.base.table.stage := by
  cases operation <;> try exact observed
  case stageTwo stage pool batch => exact ⟨observed.1, fun _ => stage⟩
  case stageThree stage pool batch =>
    refine ⟨observed.1, ?_⟩
    intro same
    have bad : FillUpStages.Stage.three = .one := observed.2 same
    cases bad
  case stageFour stage =>
    refine ⟨observed.1, ?_⟩
    intro same
    have bad : FillUpStages.Stage.four = .one := observed.2 same
    cases bad

theorem Operation.preserves_exact {t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (bindings : ExactBindings initial capacity s) (choices : operation.PhysicalChoices) :
    ExactBindings initial capacity t := by
  have old := fun kind observed => bindings kind (operation.observed_mono kind observed)
  cases operation with
  | replan other plan =>
    intro kind observed
    cases other <;> cases kind <;> first | exact (bindings _ observed).replan plan | exact bindings _ observed
  | ffPack a => exact bindings.after_ffPacking h a
  | ffOpen a choice pool batch => exact bindings.after_ffOpening h a choices pool
  | mixed a => exact bindings.after_mixed h a
  | retained b x nonneg within fits removed =>
    intro kind observed
    exact s.retained_exact b x nonneg within fits kind (choices kind observed) (old kind observed)
  | hardPack a => exact fun kind observed => a.ff_exact h kind (old kind observed)
  | hardStart a => exact fun kind observed => a.ff_exact kind (old kind observed)
  | hardAdvance a pool batch => exact fun kind observed => a.ff_exact kind (old kind observed) pool
  | immediate a pool batch => exact fun kind observed => a.ff_exact kind (old kind observed) pool
  | promote pool batch => exact fun kind observed => s.promoted_exact pool kind (old kind observed)
  | stageTwo stage pool batch => exact fun kind observed => s.cleared_exact _ pool kind (old kind observed)
  | stageThree stage pool batch => exact fun kind observed => s.cleared_exact _ pool kind (old kind observed)
  | stageFour stage => exact fun kind observed => s.cleared_exact _ _ kind (old kind observed)
  | finishFunding running short => exact fun kind observed => s.finishedFunding_exact kind (old kind observed)

end

inductive PhysicalMethodRun {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε : ℝ)
    (unused special sources : Finset (Fin m)) : List ℝ → State m ε ignored → Prop
  | initial (layout : Layout ε ignored (FillUpExecution.initial unused special ignored initialΦ).physical.packing)
      (empty : ∀ k, layout.owned k = ∅) :
      PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources []
        ⟨FillUpExecution.initial unused special ignored initialΦ, StageOneFunding.initial sources, layout⟩
  | next {xs items s t}
      (previous : PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources xs s)
      (operation : Operation initial capacity ignored ε s items t) (choices : operation.PhysicalChoices) :
      PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources (items ++ xs) t

theorem PhysicalMethodRun.toMethodRun {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources xs s) :
    MethodRun initial capacity ignored initialΦ ε unused special sources xs s := by
  induction h with
  | initial layout empty => exact MethodRun.initial layout empty
  | next previous operation choices ih => exact MethodRun.next ih operation

theorem PhysicalMethodRun.exact_bindings {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε) :
    ExactBindings initial capacity s := by
  induction h with
  | initial layout empty =>
    apply ExactBindings.empty
    intro kind
    have count := congrArg Finset.card (empty (.inl kind))
    simpa [Layout.owned, FFBinding.owned] using count
  | next previous operation choices ih =>
    exact operation.preserves_exact (previous.toMethodRun.invariants hε).1.invariants.1 ih choices

theorem PhysicalMethodRun.invariants {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s ∧
      QuotaBindings s ∧ QuarterMinusRoles s ∧ ExactBindings initial capacity s := by
  have inv := h.toMethodRun.invariants hε
  exact ⟨inv.1, inv.2.1, inv.2.2, h.exact_bindings hε⟩

end Controller
end BinStretching.RuleOne
