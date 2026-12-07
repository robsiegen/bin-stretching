module

public import BinStretching.FillUpBoundedOwnership

/-! # A dispatcher-derived exclusion propagates to all method ownership sets -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

def Action.openingAvoids {m : ℕ} (families : Family → Prop) (bins : Finset (Fin m)) : Action m → Prop
  | .ffOpen k b => families (.inl k) → b ∉ bins
  | .large b => families (.inl .large) → b ∉ bins
  | .hardStart k b | .hardAdvance k _ b => families (.inr (.inl k)) → b ∉ bins
  | .immediate b => families (.inr (.inr ())) → b ∉ bins
  | _ => True

theorem Action.openingAvoids_of_notPacked {m : ℕ} (families : Family → Prop) (bins : Finset (Fin m))
    (action : Action m) (notPacked : action.packedBin = none) : action.openingAvoids families bins := by
  cases action <;> simp_all [Action.packedBin, Action.openingAvoids]

end BinStretching.FillUpPolicy

namespace BinStretching.RuleOne.Controller

open FillUpPolicy
attribute [local instance] Classical.propDecidable

def OwnershipAvoids {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (families : Family → Prop) (bins : Finset (Fin m)) (s : State m ε ignored) : Prop :=
  ∀ kind, families kind → ∀ b ∈ s.layout.owned kind, b ∉ bins

theorem Operation.preserves_ownership_avoidance {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {families : Family → Prop} {bins : Finset (Fin m)} {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (before : OwnershipAvoids families bins s)
    (gate : ∀ action ∈ operation.events, action.openingAvoids families bins) :
    OwnershipAvoids families bins t := by
  intro kind selected b owned
  cases operation with
  | replan other plan => exact before kind selected b (by simpa [State.replanned] using owned)
  | ffPack a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · cases kind <;> cases other <;> rfl
      · rfl
      · rfl
    exact before kind selected b (same ▸ owned)
  | mixed a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · cases kind <;> cases other <;> rfl
      · rfl
      · rfl
    exact before kind selected b (same ▸ owned)
  | hardPack a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · rfl
      · cases kind <;> cases other <;> rfl
      · rfl
    exact before kind selected b (same ▸ owned)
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
        cases other <;> exact opened selected
      · exact before (.inl other) selected b old
    · exact before kind selected b owned
  | hardStart a =>
    change b ∈ a.layout.owned kind at owned
    simp only [HardStart.layout, Layout.withHard_owned, Layout.after_steps_owned] at owned
    split_ifs at owned with same
    · subst kind
      rcases Finset.mem_insert.mp owned with rfl | old
      · exact gate _ (List.mem_singleton_self _) selected
      · exact before _ selected b old
    · exact before kind selected b owned
  | hardAdvance a pool batch =>
    change b ∈ a.layout.owned kind at owned
    simp only [HardAdvance.layout, Layout.withHard_owned, Layout.after_steps_owned] at owned
    split_ifs at owned with same
    · subst kind
      rcases Finset.mem_insert.mp owned with rfl | old
      · exact gate _ (List.mem_singleton_self _) selected
      · exact before _ selected b old
    · exact before kind selected b owned
  | immediate a pool batch =>
    change b ∈ a.layout.owned kind at owned
    rw [a.owned] at owned
    split_ifs at owned with same
    · subst kind
      rcases Finset.mem_insert.mp owned with rfl | old
      · exact gate _ (List.mem_singleton_self _) selected
      · exact before _ selected b old
    · exact before kind selected b owned
  | retained | promote | stageTwo | stageThree | stageFour | finishFunding => exact before kind selected b owned

theorem ActionTrace.preserves_ownership_avoidance {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {families : Family → Prop} {bins : Finset (Fin m)} {s t : State m ε ignored}
    {first last : List (Fin m)} {items : List ℝ} {events : List (Action m)}
    (trace : ActionTrace initial capacity ignored ε s first items events t last)
    (before : OwnershipAvoids families bins s) (gate : ∀ action ∈ events, action.openingAvoids families bins) :
    OwnershipAvoids families bins t := by
  induction trace with
  | refl => exact before
  | next previous op physical ih =>
    exact op.preserves_ownership_avoidance (ih (fun action member => gate action (List.mem_append_left _ member)))
      (fun action member => gate action (List.mem_append_right _ member))

theorem Operation.stageRank_monotone {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t) :
    stageRank s.base.table.stage ≤ stageRank t.base.table.stage := by
  cases operation with
  | stageTwo stage => change stageRank s.base.table.stage ≤ stageRank .two; rw [stage]; decide
  | stageThree stage => change stageRank s.base.table.stage ≤ stageRank .three; rw [stage]; decide
  | stageFour stage => change stageRank s.base.table.stage ≤ stageRank .four; rw [stage]; decide
  | replan | ffPack | ffOpen | mixed | retained | hardPack | hardStart | hardAdvance | immediate | promote | finishFunding => exact le_rfl

theorem ActionTrace.stageRank_monotone {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {first last : List (Fin m)} {items : List ℝ} {events : List (Action m)}
    (trace : ActionTrace initial capacity ignored ε s first items events t last) :
    stageRank s.base.table.stage ≤ stageRank t.base.table.stage := by
  induction trace with
  | refl => exact le_rfl
  | next previous op physical ih => exact ih.trans op.stageRank_monotone

end BinStretching.RuleOne.Controller

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem not_four_of_rank_le (s t : FillUpStages.Stage) (rank : stageRank s ≤ stageRank t)
    (early : t ≠ .four) : s ≠ .four := by
  cases s <;> cases t <;> simp_all [stageRank]

theorem Updated.preserves_ownership_avoidance {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {families : Family → Prop} {bins : Finset (Fin m)}
    {before after : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs}
    (update : Updated before after) (bound : OwnershipAvoids families bins before.state) :
    OwnershipAvoids families bins after.state :=
  update.2.2.2.preserves_ownership_avoidance bound
    (by intro action member; have eq := List.mem_singleton.mp member; subst action; trivial)

theorem AlgorithmStep.stageRank_monotone {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest) :
    stageRank r.prepared.state.base.table.stage ≤ stageRank t.prepared.state.base.table.stage := by
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    rw [update.2.1]; exact trace.stageRank_monotone
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    rw [update.2.1]; exact trace.stageRank_monotone
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    rw [update.2.1]; exact trace.stageRank_monotone

theorem AlgorithmRun.stageRank_monotone {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest) :
    stageRank r.prepared.state.base.table.stage ≤ stageRank t.prepared.state.base.table.stage := by
  induction run with
  | refl => exact le_rfl
  | step first later ih => exact first.stageRank_monotone.trans ih

end BinStretching.FillUpPolicy
