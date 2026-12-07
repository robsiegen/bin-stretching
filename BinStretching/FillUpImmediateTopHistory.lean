module

public import BinStretching.FillUpImmediateTopOpening

/-! # Immediate outside targets are paid by distinct top items throughout the execution -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open FillUpPolicy
attribute [local instance] Classical.propDecidable

def ImmediateTopBeyond {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (barrier : Fin m)
    (s : State m ε ignored) : Prop :=
  4 * ((s.layout.owned (.inr (.inr ()))).filter (barrier < ·)).card ≤
    (s.layout.methods.immediate.map (topWeight ε)).sum

theorem Operation.preserves_immediate_top {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {barrier : Fin m} {s t : State m ε ignored} {items : List ℝ}
    (op : Operation initial capacity ignored ε s items t) (before : ImmediateTopBeyond barrier s)
    (gate : ∀ action ∈ op.events, ∀ b, action = .immediate b → barrier < b →
      ∀ x ∈ items, 4 ≤ topWeight ε x) : ImmediateTopBeyond barrier t := by
  cases op with
  | replan kind plan => exact before
  | ffPack | ffOpen | mixed | retained | hardPack | hardStart | hardAdvance | promote |
      stageTwo | stageThree | stageFour | finishFunding => exact before
  | immediate a pool batch =>
    change 4 * ((a.layout.owned (.inr (.inr ()))).filter (barrier < ·)).card ≤
      ((a.x :: s.layout.methods.immediate).map (topWeight ε)).sum
    rw [a.owned, ite_eq_left rfl]
    simp only [List.map_cons, List.sum_cons]
    by_cases beyond : barrier < a.bin
    · rw [Finset.filter_insert, ite_eq_left beyond]
      have count := Finset.card_insert_le a.bin ((s.layout.owned (.inr (.inr ()))).filter (barrier < ·))
      have weight := gate _ (List.mem_singleton_self _) a.bin rfl beyond a.x (by simp)
      unfold ImmediateTopBeyond at before
      omega
    · rw [Finset.filter_insert, ite_eq_right beyond]
      exact before.trans (Nat.le_add_left _ _)

theorem ActionTrace.preserves_immediate_top {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {barrier : Fin m} {s t : State m ε ignored} {first last : List (Fin m)}
    {items : List ℝ} {events : List (Action m)}
    (trace : ActionTrace initial capacity ignored ε s first items events t last)
    (before : ImmediateTopBeyond barrier s)
    (gate : ∀ action ∈ events, ∀ b, action = .immediate b → barrier < b →
      ∀ x ∈ items, 4 ≤ topWeight ε x) : ImmediateTopBeyond barrier t := by
  induction trace with
  | refl => exact before
  | next previous op physical ih =>
    apply op.preserves_immediate_top
    · apply ih
      intro action member b equal beyond x hx
      exact gate action (List.mem_append_left _ member) b equal beyond x (List.mem_append_right _ hx)
    · intro action member b equal beyond x hx
      exact gate action (List.mem_append_right _ member) b equal beyond x (List.mem_append_left _ hx)

end BinStretching.RuleOne.Controller

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Updated.preserves_immediate_top {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {barrier : Fin m}
    {before after : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs}
    (update : Updated before after) (paid : ImmediateTopBeyond barrier before.state) :
    ImmediateTopBeyond barrier after.state :=
  update.2.2.2.preserves_immediate_top paid (by simp)

theorem AlgorithmStep.preserves_immediate_top {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest)
    (barrier : Fin m) (witness : barrier ∈ outside t.prepared.state.base.physical.pool)
    (hε : Admissible ε) (before : ImmediateTopBeyond barrier r.prepared.state) :
    ImmediateTopBeyond barrier t.prepared.state := by
  have oldWitness := step.pool_steps.outside_witness barrier witness
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    apply update.preserves_immediate_top
    apply trace.preserves_immediate_top before
    intro event member c equal beyond y hy
    have same := List.mem_singleton.mp member
    have item := List.mem_singleton.mp hy
    rw [same] at equal
    subst y
    have high := dispatch_immediate_top_beyond initial (fun _ => 18 - 2 * ε) classes barrier r.prepared.state
      r.prepared.firstUse x r.settled.1 oldWitness c (selected.trans equal) beyond
    simp only [topWeight, not_le.mpr high, ite_false]
    have first : ¬x ≤ 3 - 3 * ε := by linarith [hε.1]
    have second : ¬x ≤ 5 + ε := by linarith [hε.1]
    have third : ¬x ≤ 9 - ε := by linarith [hε.1]
    simp [first, second, third]
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    exact update.preserves_immediate_top (trace.preserves_immediate_top before (by simp))
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    exact update.preserves_immediate_top (trace.preserves_immediate_top before (by simp))

theorem AlgorithmRun.preserves_immediate_top {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest)
    (barrier : Fin m) (witness : barrier ∈ outside t.prepared.state.base.physical.pool)
    (hε : Admissible ε) (before : ImmediateTopBeyond barrier r.prepared.state) :
    ImmediateTopBeyond barrier t.prepared.state := by
  induction run with
  | refl => exact before
  | step first later ih => exact ih witness (first.preserves_immediate_top barrier
      (later.pool_steps.outside_witness barrier witness) hε before)

theorem Result.immediate_top_beyond {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool) :
    ImmediateTopBeyond barrier result.final.prepared.state := by
  apply result.execution.preserves_immediate_top barrier witness result.assumptions.admissible
  apply result.initialUpdate.preserves_immediate_top
  have empty : result.before.state.layout.owned (.inr (.inr ())) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b owned
    have occupied := result.before.state.layout.owned_nonempty _ b owned
    rw [result.initialBase] at occupied
    exact occupied rfl
  simp [ImmediateTopBeyond, empty]

end BinStretching.FillUpPolicy
