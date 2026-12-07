module

public import BinStretching.FillUpOpeningBarrier

/-! # The right-hand coverage barrier persists in the physical ownership sets -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open FillUpPolicy
attribute [local instance] Classical.propDecidable

def BoundedFamily : Family → Prop
  | .inl k => k ≠ .quarterMinus
  | .inr (.inl _) => False
  | .inr (.inr _) => True

def BoundedOwnership {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (barrier : Fin m)
    (s : State m ε ignored) : Prop :=
  ∀ kind, BoundedFamily kind → ∀ b ∈ s.layout.owned kind, b ≤ barrier

theorem Operation.preserves_bounded_ownership {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {barrier : Fin m} {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (before : BoundedOwnership barrier s)
    (gate : ∀ action ∈ operation.events, action.boundedOpening barrier) :
    BoundedOwnership barrier t := by
  intro kind bounded b owned
  cases operation with
  | replan other plan => exact before kind bounded b (by simpa [State.replanned] using owned)
  | ffPack a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · cases kind <;> cases other <;> rfl
      · rfl
      · rfl
    exact before kind bounded b (same ▸ owned)
  | mixed a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · cases kind <;> cases other <;> rfl
      · rfl
      · rfl
    exact before kind bounded b (same ▸ owned)
  | hardPack a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · rfl
      · cases kind <;> cases other <;> rfl
      · rfl
    exact before kind bounded b (same ▸ owned)
  | ffOpen a role pool batch =>
    rename_i other
    change b ∈ a.layout.owned kind at owned
    simp only [FFOpening.layout, Layout.withFF_owned, Layout.after_steps_owned] at owned
    split_ifs at owned with same
    · subst kind
      have expansion : a.binding.owned = insert a.bin (s.layout.ffBinding other).owned :=
        (s.layout.ffBinding other).after_open_owned a.j a.next a.bin (a.fresh (.inl other)) a.x a.release a.method.run
      rw [expansion] at owned
      rcases Finset.mem_insert.mp owned with rfl | old
      · have opened := gate _ (List.mem_singleton_self _)
        cases other <;> simp_all [BoundedFamily, FFKind.openAction, Action.boundedOpening]
      · exact before (.inl other) bounded b old
    · exact before kind bounded b owned
  | hardStart a =>
    change b ∈ a.layout.owned kind at owned
    simp only [HardStart.layout, Layout.withHard_owned, Layout.after_steps_owned] at owned
    split_ifs at owned with same
    · subst kind; contradiction
    · exact before kind bounded b owned
  | hardAdvance a pool batch =>
    change b ∈ a.layout.owned kind at owned
    simp only [HardAdvance.layout, Layout.withHard_owned, Layout.after_steps_owned] at owned
    split_ifs at owned with same
    · subst kind; contradiction
    · exact before kind bounded b owned
  | immediate a pool batch =>
    change b ∈ a.layout.owned kind at owned
    rw [a.owned] at owned
    split_ifs at owned
    · rcases Finset.mem_insert.mp owned with rfl | old
      · exact gate _ (List.mem_singleton_self _)
      · exact before kind bounded b old
    · exact before kind bounded b owned
  | retained | promote | stageTwo | stageThree | stageFour | finishFunding => exact before kind bounded b owned

theorem ActionTrace.preserves_bounded_ownership {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {barrier : Fin m} {s t : State m ε ignored} {first last : List (Fin m)} {items : List ℝ} {events : List (Action m)}
    (trace : ActionTrace initial capacity ignored ε s first items events t last)
    (before : BoundedOwnership barrier s) (gate : ∀ action ∈ events, action.boundedOpening barrier) :
    BoundedOwnership barrier t := by
  induction trace with
  | refl => exact before
  | next previous op physical ih =>
    exact op.preserves_bounded_ownership (ih (fun action member => gate action (List.mem_append_left _ member)))
      (fun action member => gate action (List.mem_append_right _ member))

end BinStretching.RuleOne.Controller

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Updated.preserves_bounded_ownership {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {barrier : Fin m}
    {before after : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs}
    (update : Updated before after) (bounded : BoundedOwnership barrier before.state) :
    BoundedOwnership barrier after.state :=
  update.2.2.2.preserves_bounded_ownership bounded (by intro action member; have eq := List.mem_singleton.mp member; subst action; trivial)

theorem AlgorithmStep.preserves_bounded_ownership {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest)
    (barrier : Fin m) (witness : barrier ∈ outside t.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty)
    (bounded : BoundedOwnership barrier r.prepared.state) : BoundedOwnership barrier t.prepared.state := by
  have before := step.pool_steps.outside_witness barrier witness
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    apply update.preserves_bounded_ownership
    apply trace.preserves_bounded_ownership bounded
    intro event member
    have same := List.mem_singleton.mp member
    subst event
    rw [← selected]
    exact dispatch_bounded _ _ _ _ _ _ _ r.settled.1 before notPair nonempty
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    apply update.preserves_bounded_ownership
    apply trace.preserves_bounded_ownership bounded
    intro event member
    rcases eventSpec with rfl | ⟨rfl, rfl⟩
    · have eq := List.mem_singleton.mp member
      subst event
      cases action <;> simp_all [Action.packedBin, Action.boundedOpening]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> trivial
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    apply update.preserves_bounded_ownership
    apply trace.preserves_bounded_ownership bounded
    intro event member
    rcases eventSpec with rfl | ⟨_, rfl⟩
    · have eq := List.mem_singleton.mp member
      subst event
      trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> trivial

theorem AlgorithmRun.preserves_bounded_ownership {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest)
    (barrier : Fin m) (witness : barrier ∈ outside t.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty)
    (bounded : BoundedOwnership barrier r.prepared.state) : BoundedOwnership barrier t.prepared.state := by
  induction run with
  | refl => exact bounded
  | step first later ih =>
    exact ih witness (first.preserves_bounded_ownership barrier
      (later.pool_steps.outside_witness barrier witness) notPair nonempty bounded)

end BinStretching.FillUpPolicy
