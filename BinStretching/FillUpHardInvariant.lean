module

public import BinStretching.FillUpProfileInvariant

/-! # Live quota records and their physical capacity bounds

Bounds refer to the current physical bin, so old items may keep their
earlier, larger size threshold after beta increases. Future and retired
large-plus periods are distinguished despite sharing the table slot.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

noncomputable def hardBeta (ε β₀ : ℝ) : HardKind → ℝ
  | .quarterPlus | .largePlusAfter => betaThree ε β₀
  | .largeMinus | .largePlusBefore => betaTwo ε β₀

def dormant (stage : FillUpStages.Stage) (kind : HardKind) : Prop :=
  kind = .largePlusAfter ∧ (stage = .one ∨ stage = .two)

def retired (stage : FillUpStages.Stage) (kind : HardKind) : Prop :=
  kind = .largePlusBefore ∧ (stage = .three ∨ stage = .four)

def hardLive (stage : FillUpStages.Stage) (kind : HardKind) : Prop :=
  ¬dormant stage kind ∧ ¬retired stage kind

def HardEmpty {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) (kind : HardKind) : Prop :=
  (s.layout.methods.hard kind).items = [] ∧
    (s.layout.methods.hard kind).state = ⟨⟨0, 0, .special⟩, [], 0⟩

def HardBounds {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (initial capacity : Fin m → ℝ)
    (s : State m ε ignored) (kind : HardKind) (b : Fin m) : Prop :=
  ∀ x ∈ (s.layout.methods.hard kind).state.active,
    (kind.quota (s.layout.methods.hard kind).state.schedule.phase : ℝ) * x ≤ capacity b - initial b

def HardLocation {m : ℕ} (initial : Fin m → ℝ) (ε β₀ : ℝ) (stage : FillUpStages.Stage)
    (kind : HardKind) (phase : GroupSchedule.Phase) (b : Fin m) : Prop :=
  phase = .outside → if kind = .largeMinus then initial b ≤ beta ε β₀ stage else initial b = 0

def HardRecord {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (initial capacity : Fin m → ℝ) (β₀ : ℝ)
    (s : State m ε ignored) (kind : HardKind) : Prop :=
    (retired s.base.table.stage kind ∨
      (dormant s.base.table.stage kind ∧ HardEmpty s kind) ∨
      hardLive s.base.table.stage kind ∧
        ((HardEmpty s kind ∧ s.base.table.active kind.tableKind = ∅) ∨
        ∃ b, HardCurrent s kind b ∧ HardBounds initial capacity s kind b ∧
          HardLocation initial ε β₀ s.base.table.stage kind (s.layout.methods.hard kind).state.schedule.phase b))

def HardReady {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (initial capacity : Fin m → ℝ) (β₀ : ℝ)
    (s : State m ε ignored) : Prop :=
  ∀ kind, (s.layout.methods.hard kind).β = hardBeta ε β₀ kind ∧ HardRecord initial capacity β₀ s kind

structure HardTransport {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s t : State m ε ignored) : Prop where
  stage : t.base.table.stage = s.base.table.stage
  methods : ∀ kind, t.layout.methods.hard kind = s.layout.methods.hard kind
  active : ∀ kind : HardKind, t.base.table.active kind.tableKind = s.base.table.active kind.tableKind
  bindings : ∀ kind b, HardCurrent s kind b → HardCurrent t kind b

theorem HardTransport.ready {m : ℕ} {ε β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} (tr : HardTransport s t) (before : HardReady initial capacity β₀ s) :
    HardReady initial capacity β₀ t := by
  intro kind
  have old := before kind
  refine ⟨(congrArg HardMethod.β (tr.methods kind)).trans old.1, ?_⟩
  rcases old.2 with done | waiting | ⟨live, empty | ⟨b, binding, bounds, location⟩⟩
  · exact Or.inl (tr.stage ▸ done)
  · refine Or.inr (Or.inl ⟨tr.stage ▸ waiting.1, ?_⟩)
    simpa only [HardEmpty, tr.methods kind] using waiting.2
  · refine Or.inr (Or.inr ⟨tr.stage ▸ live, Or.inl ⟨?_, ?_⟩⟩)
    · simpa only [HardEmpty, tr.methods kind] using empty.1
    · exact (tr.active kind).trans empty.2
  · refine Or.inr (Or.inr ⟨tr.stage ▸ live, Or.inr ⟨b, tr.bindings kind b binding, ?_, ?_⟩⟩)
    · simpa only [HardBounds, tr.methods kind] using bounds
    · simpa only [HardLocation, tr.stage, tr.methods kind] using location

def Operation.NonHard {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ} (op : Operation initial capacity ignored ε s items t) : Prop :=
  match op with
  | .hardPack _ | .hardStart _ | .hardAdvance _ _ _ | .stageTwo _ _ _ _ | .stageThree _ _ _ _ | .stageFour _ _ => False
  | _ => True

theorem Operation.hard_transport {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs items : List ℝ} {s t : State m ε ignored}
    (op : Operation initial capacity ignored ε s items t)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s) (nonhard : Operation.NonHard op) :
    HardTransport s t := by
  cases op with
  | replan kind plan =>
    refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_⟩
    intro k b binding
    exact ⟨binding.owned, binding.unclosed, binding.active, binding.contents, binding.phase⟩
  | ffPack a => exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ b => b.after_ffPacking h a⟩
  | mixed a => exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ b => b.after_mixed h a⟩
  | retained b x nonneg within fits removed =>
    exact ⟨rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ binding => binding.after_retained h.components.1.tracked b x nonneg within fits removed⟩
  | ffOpen a role pool batch =>
    refine ⟨rfl, fun _ => rfl, ?_, fun _ _ b => b.after_ffOpening h.components.1.tracked a pool batch⟩
    intro k
    rename_i other
    have ne : k.tableKind ≠ other.tableKind := by cases k <;> cases other <;> decide
    exact Function.update_of_ne ne _ _
  | immediate a pool batch =>
    exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ b => b.after_immediate a pool batch⟩
  | promote pool batch =>
    exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ b => b.after_promotions h.components.1.tracked batch⟩
  | finishFunding running short =>
    exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ b => b.after_finish_funding⟩
  | hardPack | hardStart | hardAdvance | stageTwo | stageThree | stageFour => exact False.elim nonhard

end BinStretching.FillUpPolicy
