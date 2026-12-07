module

public import BinStretching.FillUpHardLowOpening

/-! # The dispatcher's low-bin restriction persists through the complete run -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open FillUpPolicy
attribute [local instance] Classical.propDecidable

def HardLowOwnership {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (barrier : Fin m) (s : State m ε ignored) : Prop :=
  ∀ kind, kind ≠ .largeMinus → ∀ b ∈ s.layout.hardOwned kind, barrier < b → b ∈ classes.empty

theorem Operation.preserves_hard_low_ownership {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {classes : Classes m} {barrier : Fin m} {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (before : HardLowOwnership classes barrier s)
    (gate : ∀ action ∈ operation.events, action.hardLowOpening classes barrier) :
    HardLowOwnership classes barrier t := by
  cases operation with
  | replan | ffPack | ffOpen | mixed | retained | immediate | promote | stageTwo | stageThree | stageFour | finishFunding => exact before
  | @hardPack other a =>
    intro kind different b owned later
    change b ∈ Function.update s.layout.hardOwned other (s.layout.hardOwned other) kind at owned
    by_cases same : kind = other
    · subst kind
      exact before other different b (by simpa only [Function.update_self] using owned) later
    · exact before kind different b (by simpa only [Function.update_of_ne same] using owned) later
  | @hardStart other a =>
    intro kind different b owned later
    change b ∈ Function.update s.layout.hardOwned other (insert a.bin (s.layout.hardOwned other)) kind at owned
    by_cases same : kind = other
    · subst kind
      simp only [Function.update_self, Finset.mem_insert] at owned
      rcases owned with rfl | old
      · have opened := gate _ (List.mem_singleton_self _)
        rcases opened with minus | earlier | empty
        · exact False.elim (different minus)
        · exact False.elim ((not_lt_of_ge earlier) later)
        · exact empty
      · exact before other different b old later
    · exact before kind different b (by simpa only [Function.update_of_ne same] using owned) later
  | @hardAdvance other a pool batch =>
    intro kind different b owned later
    change b ∈ Function.update s.layout.hardOwned other (insert a.bin (s.layout.hardOwned other)) kind at owned
    by_cases same : kind = other
    · subst kind
      simp only [Function.update_self, Finset.mem_insert] at owned
      rcases owned with rfl | old
      · have opened := gate _ (List.mem_singleton_self _)
        rcases opened with minus | earlier | empty
        · exact False.elim (different minus)
        · exact False.elim ((not_lt_of_ge earlier) later)
        · exact empty
      · exact before other different b old later
    · exact before kind different b (by simpa only [Function.update_of_ne same] using owned) later

theorem ActionTrace.preserves_hard_low_ownership {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {classes : Classes m} {barrier : Fin m} {s t : State m ε ignored}
    {first last : List (Fin m)} {items : List ℝ} {events : List (Action m)}
    (trace : ActionTrace initial capacity ignored ε s first items events t last)
    (before : HardLowOwnership classes barrier s)
    (gate : ∀ action ∈ events, action.hardLowOpening classes barrier) :
    HardLowOwnership classes barrier t := by
  induction trace with
  | refl => exact before
  | next previous op physical ih =>
    exact op.preserves_hard_low_ownership
      (ih (fun action member => gate action (List.mem_append_left _ member)))
      (fun action member => gate action (List.mem_append_right _ member))

end BinStretching.RuleOne.Controller

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Updated.preserves_hard_low_ownership {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {classes : Classes m} {barrier : Fin m}
    {before after : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs}
    (update : Updated before after) (bounded : HardLowOwnership classes barrier before.state) :
    HardLowOwnership classes barrier after.state :=
  update.2.2.2.preserves_hard_low_ownership bounded
    (by intro action member; have eq := List.mem_singleton.mp member; subst action; trivial)

theorem AlgorithmStep.preserves_hard_low_ownership {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest)
    (barrier : Fin m) (witness : barrier ∈ outside t.prepared.state.base.physical.pool)
    (bounded : HardLowOwnership classes barrier r.prepared.state) :
    HardLowOwnership classes barrier t.prepared.state := by
  have before := step.pool_steps.outside_witness barrier witness
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    apply update.preserves_hard_low_ownership
    apply trace.preserves_hard_low_ownership bounded
    intro event member
    have same := List.mem_singleton.mp member
    subst event
    rw [← selected]
    exact dispatch_hard_low _ _ _ _ _ _ _ r.settled.1 before
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    apply update.preserves_hard_low_ownership
    apply trace.preserves_hard_low_ownership bounded
    intro event member
    rcases eventSpec with rfl | ⟨rfl, rfl⟩
    · have eq := List.mem_singleton.mp member
      subst event
      cases action <;> simp_all [Action.packedBin, Action.hardLowOpening]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> trivial
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    apply update.preserves_hard_low_ownership
    apply trace.preserves_hard_low_ownership bounded
    intro event member
    rcases eventSpec with rfl | ⟨_, rfl⟩
    · have eq := List.mem_singleton.mp member
      subst event
      trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> trivial

theorem AlgorithmRun.preserves_hard_low_ownership {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest)
    (barrier : Fin m) (witness : barrier ∈ outside t.prepared.state.base.physical.pool)
    (bounded : HardLowOwnership classes barrier r.prepared.state) :
    HardLowOwnership classes barrier t.prepared.state := by
  induction run with
  | refl => exact bounded
  | step first later ih =>
    exact ih witness (first.preserves_hard_low_ownership barrier
      (later.pool_steps.outside_witness barrier witness) bounded)

theorem Result.hard_low_ownership {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool) :
    HardLowOwnership classes barrier result.final.prepared.state := by
  apply result.execution.preserves_hard_low_ownership barrier witness
  apply result.initialUpdate.preserves_hard_low_ownership
  intro kind _ b member _
  have occupied := result.before.state.layout.owned_nonempty (.inr (.inl kind)) b member
  rw [result.initialBase] at occupied
  exact False.elim (occupied rfl)

end BinStretching.FillUpPolicy
