module

public import BinStretching.FillUpEarlyOpening

/-! # The early empty-bin exclusions hold for the entire actual execution -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem AlgorithmStep.preserves_early_empty_avoidance {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest)
    (hε : Admissible ε) (lowBeta : classes.betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin m) (witness : barrier ∈ outside t.prepared.state.base.physical.pool)
    (beyond : ∀ b ∈ classes.empty, barrier < b) (separate : Disjoint classes.lowKinds classes.empty)
    (early : t.prepared.state.base.table.stage ≠ .four)
    (before : OwnershipAvoids EarlyEmptyFamily classes.empty r.prepared.state) :
    OwnershipAvoids EarlyEmptyFamily classes.empty t.prepared.state := by
  have oldWitness := step.pool_steps.outside_witness barrier witness
  have oldEarly := not_four_of_rank_le _ _ step.stageRank_monotone early
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    apply update.preserves_ownership_avoidance
    apply trace.preserves_ownership_avoidance before
    intro event member
    have same := List.mem_singleton.mp member
    subst event
    have gate := dispatch_avoids_early initial (fun _ => 18 - 2 * ε) classes barrier r.prepared.state
      r.prepared.firstUse x hε lowBeta r.settled.1 oldWitness beyond separate oldEarly
    rwa [selected] at gate
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    apply update.preserves_ownership_avoidance
    apply trace.preserves_ownership_avoidance before
    intro event member
    rcases eventSpec with rfl | ⟨rfl, rfl⟩
    · have same := List.mem_singleton.mp member
      subst event
      exact Action.openingAvoids_of_notPacked _ _ _ notPacking
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> trivial
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    apply update.preserves_ownership_avoidance
    apply trace.preserves_ownership_avoidance before
    intro event member
    rcases eventSpec with rfl | ⟨_, rfl⟩
    · have same := List.mem_singleton.mp member
      subst event
      trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> trivial

theorem AlgorithmRun.preserves_early_empty_avoidance {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest)
    (hε : Admissible ε) (lowBeta : classes.betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin m) (witness : barrier ∈ outside t.prepared.state.base.physical.pool)
    (beyond : ∀ b ∈ classes.empty, barrier < b) (separate : Disjoint classes.lowKinds classes.empty)
    (early : t.prepared.state.base.table.stage ≠ .four)
    (before : OwnershipAvoids EarlyEmptyFamily classes.empty r.prepared.state) :
    OwnershipAvoids EarlyEmptyFamily classes.empty t.prepared.state := by
  induction run with
  | refl => exact before
  | step first later ih =>
    exact ih witness early (first.preserves_early_empty_avoidance hε lowBeta barrier
      (later.pool_steps.outside_witness barrier witness) beyond separate
      (not_four_of_rank_le _ _ later.stageRank_monotone early) before)

theorem Result.early_empty_avoidance {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (lowBeta : classes.betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (nonempty : barrier ∉ classes.empty) (separate : Disjoint classes.lowKinds classes.empty)
    (early : result.final.prepared.state.base.table.stage ≠ .four) :
    OwnershipAvoids EarlyEmptyFamily classes.empty result.final.prepared.state := by
  apply result.execution.preserves_early_empty_avoidance result.assumptions.admissible lowBeta barrier witness
    (result.empty_beyond barrier witness nonempty) separate early
  apply result.initialUpdate.preserves_ownership_avoidance
  intro kind selected b member
  have occupied := result.before.state.layout.owned_nonempty kind b member
  rw [result.initialBase] at occupied
  exact False.elim (occupied rfl)

theorem Result.early_family_empty_inter {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (lowBeta : classes.betaInitial ≤ (9 - ε) / 2)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (nonempty : barrier ∉ classes.empty) (separate : Disjoint classes.lowKinds classes.empty)
    (early : result.final.prepared.state.base.table.stage ≠ .four) (kind : Family) (selected : EarlyEmptyFamily kind) :
    classes.empty ∩ result.final.prepared.state.layout.owned kind = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b member
  obtain ⟨empty, owned⟩ := Finset.mem_inter.mp member
  exact result.early_empty_avoidance lowBeta barrier witness nonempty separate early kind selected b owned empty

end BinStretching.FillUpPolicy
