module

public import BinStretching.RuleOneLiveFirstFit

/-! # The active First Fit entries agree with their live method traces -/

@[expose] public section

namespace BinStretching.RuleOne

def FFKind.current (kind : FFKind) (stage : FillUpStages.Stage) : Prop :=
  kind = .quarter ∨ kind = .large → stage = .one

namespace Controller

def ActiveBindings {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : Prop :=
  ∀ kind, kind.current s.base.table.stage → s.base.table.active kind.tableKind = (s.layout.ffBinding kind).active

section

variable {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ} {s : State m ε ignored}

theorem ActiveBindings.after_ffPacking (bindings : ActiveBindings s)
    {other : FFKind} (a : FFPacking initial capacity ignored s other) : ActiveBindings a.state := by
  intro kind current
  cases other <;> cases kind <;> exact bindings _ current

theorem ActiveBindings.after_mixed (bindings : ActiveBindings s)
    {other : FFKind} (a : MixedInsertion initial capacity ignored s other) : ActiveBindings a.state := by
  intro kind current
  cases other <;> cases kind <;> exact bindings _ current

theorem ActiveBindings.after_ffOpening (bindings : ActiveBindings s)
    {other : FFKind} (a : FFOpening initial capacity ignored s other) (pool : BinPool.State m) :
    ActiveBindings (a.state pool) := by
  intro kind current
  by_cases same : kind = other
  · subst kind
    exact a.maintains_active pool
  · cases other <;> cases kind <;> first | exact False.elim (same rfl) | exact bindings _ current

theorem ActiveBindings.after_hardAdvance (bindings : ActiveBindings s)
    {other : HardKind} (a : HardAdvance initial capacity ignored s other) (pool : BinPool.State m) :
    ActiveBindings (a.state pool) := by
  intro kind current
  have different : kind.tableKind ≠ other.tableKind := by cases kind <;> cases other <;> decide
  change Function.update s.base.table.active other.tableKind {a.bin} kind.tableKind = (s.layout.ffBinding kind).active
  rw [Function.update_of_ne different]
  exact bindings kind current

theorem ActiveBindings.after_hardStart (bindings : ActiveBindings s)
    {other : HardKind} (a : HardStart initial capacity ignored s other) : ActiveBindings a.state := by
  intro kind current
  have different : kind.tableKind ≠ other.tableKind := by cases kind <;> cases other <;> decide
  change Function.update s.base.table.active other.tableKind {a.bin} kind.tableKind = (s.layout.ffBinding kind).active
  rw [Function.update_of_ne different]
  exact bindings kind current

theorem Operation.current_mono {t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t) (kind : FFKind)
    (current : kind.current t.base.table.stage) : kind.current s.base.table.stage := by
  cases operation <;> try exact current
  case stageTwo stage pool batch => exact fun _ => stage
  case stageThree stage pool batch =>
    intro same
    have bad : FillUpStages.Stage.three = .one := current same
    cases bad
  case stageFour stage =>
    intro same
    have bad : FillUpStages.Stage.four = .one := current same
    cases bad

theorem Operation.preserves_active {t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t) (bindings : ActiveBindings s) : ActiveBindings t := by
  have old := fun kind current => bindings kind (operation.current_mono kind current)
  cases operation with
  | replan other plan => intro kind current; cases other <;> cases kind <;> exact old _ current
  | ffPack a => exact bindings.after_ffPacking a
  | ffOpen a choice pool batch => exact bindings.after_ffOpening a pool
  | mixed a => exact bindings.after_mixed a
  | retained b x nonneg within fits removed => exact old
  | hardPack a => exact old
  | hardStart a => exact bindings.after_hardStart a
  | hardAdvance a pool batch => exact bindings.after_hardAdvance a pool
  | immediate a pool batch => exact old
  | promote pool batch => exact old
  | stageTwo stage pool batch =>
    intro kind current
    cases kind with
    | quarter => have bad : FillUpStages.Stage.two = .one := current (Or.inl rfl); cases bad
    | large => have bad : FillUpStages.Stage.two = .one := current (Or.inr rfl); cases bad
    | firstSmall | secondSmall | easy | quarterMinus => exact old _ current
  | stageThree stage pool batch => intro kind current; cases kind <;> exact old _ current
  | stageFour stage => exact old
  | finishFunding running short => exact old

end

theorem MethodRun.active_bindings {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) : ActiveBindings s := by
  induction h with
  | initial layout empty =>
    intro kind current
    change ∅ = (layout.ffBinding kind).active
    have owned : (layout.ffBinding kind).owned = ∅ := empty (.inl kind)
    simp [FFBinding.active, owned]
  | next previous operation ih => exact operation.preserves_active ih


end Controller
end BinStretching.RuleOne
