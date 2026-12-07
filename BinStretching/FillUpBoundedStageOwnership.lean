module

public import BinStretching.FillUpOwnershipAvoidance

/-! # Generic ownership exclusions below a fixed stage rank -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem AlgorithmStep.preserves_bounded_stage_avoidance {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest)
    (barrier : Fin m) (families : Family → Prop) (bins : Finset (Fin m)) (rank : ℕ)
    (guard : ∀ (s : State m ε credit.first) (firstUse : List (Fin m)) (x : ℝ),
      BinPool.Ordered s.base.physical.pool → barrier ∈ outside s.base.physical.pool →
      stageRank s.base.table.stage ≤ rank →
      (dispatch initial (fun _ => 18 - 2 * ε) classes s firstUse x).openingAvoids families bins)
    (witness : barrier ∈ outside t.prepared.state.base.physical.pool)
    (early : stageRank t.prepared.state.base.table.stage ≤ rank)
    (before : OwnershipAvoids families bins r.prepared.state) :
    OwnershipAvoids families bins t.prepared.state := by
  have oldWitness := step.pool_steps.outside_witness barrier witness
  have oldEarly := step.stageRank_monotone.trans early
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    apply update.preserves_ownership_avoidance
    apply trace.preserves_ownership_avoidance before
    intro event member
    have same := List.mem_singleton.mp member
    subst event
    have gate := guard r.prepared.state r.prepared.firstUse x r.settled.1 oldWitness oldEarly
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

theorem AlgorithmRun.preserves_bounded_stage_avoidance {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest)
    (barrier : Fin m) (families : Family → Prop) (bins : Finset (Fin m)) (rank : ℕ)
    (guard : ∀ (s : State m ε credit.first) (firstUse : List (Fin m)) (x : ℝ),
      BinPool.Ordered s.base.physical.pool → barrier ∈ outside s.base.physical.pool →
      stageRank s.base.table.stage ≤ rank →
      (dispatch initial (fun _ => 18 - 2 * ε) classes s firstUse x).openingAvoids families bins)
    (witness : barrier ∈ outside t.prepared.state.base.physical.pool)
    (early : stageRank t.prepared.state.base.table.stage ≤ rank)
    (before : OwnershipAvoids families bins r.prepared.state) :
    OwnershipAvoids families bins t.prepared.state := by
  induction run with
  | refl => exact before
  | step first later ih =>
    exact ih witness early (first.preserves_bounded_stage_avoidance barrier families bins rank guard
      (later.pool_steps.outside_witness barrier witness)
      (later.stageRank_monotone.trans early) before)

theorem Result.bounded_stage_avoidance {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (families : Family → Prop) (bins : Finset (Fin m)) (rank : ℕ)
    (guard : ∀ (s : State m ε credit.first) (firstUse : List (Fin m)) (x : ℝ),
      BinPool.Ordered s.base.physical.pool → barrier ∈ outside s.base.physical.pool →
      stageRank s.base.table.stage ≤ rank →
      (dispatch initial (fun _ => 18 - 2 * ε) classes s firstUse x).openingAvoids families bins)
    (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (early : stageRank result.final.prepared.state.base.table.stage ≤ rank) :
    OwnershipAvoids families bins result.final.prepared.state := by
  apply result.execution.preserves_bounded_stage_avoidance barrier families bins rank guard witness early
  apply result.initialUpdate.preserves_ownership_avoidance
  intro kind selected b member
  have occupied := result.before.state.layout.owned_nonempty kind b member
  rw [result.initialBase] at occupied
  exact False.elim (occupied rfl)

end BinStretching.FillUpPolicy
