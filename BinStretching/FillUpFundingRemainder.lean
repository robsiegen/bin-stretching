module

public import BinStretching.FillUpCoverageBarrier
public import BinStretching.FillUpFundingRequest

/-! # At most two Stage-1 sources can remain after the first stage

The public run specification permits a bare Stage-2 event. This theorem
therefore retains the possible two-source remainder instead of assuming
that the final funding action was recorded.
-/

@[expose] public section

namespace BinStretching.StageOneFunding

theorem Step.available_subset {m : ℕ} {s t : State m} (step : Step s t) : t.available ⊆ s.available := by
  cases step
  · exact Finset.erase_subset _ _
  · exact Finset.sdiff_subset
  · exact Finset.empty_subset _

end BinStretching.StageOneFunding

namespace BinStretching.RuleOne.Controller

open FillUpPolicy

theorem FundingMove.available_subset {m : ℕ} {s t : StageOneFunding.State m}
    (move : FundingMove s t) : t.available ⊆ s.available := by
  cases move with
  | idle => exact Finset.Subset.refl _
  | spend step => exact step.available_subset

theorem Operation.funding_available_subset {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t) : t.funding.available ⊆ s.funding.available := by
  cases operation with
  | ffOpen a => exact a.funds.move.available_subset
  | finishFunding => exact Finset.empty_subset _
  | replan | ffPack | mixed | retained | hardPack | hardStart | hardAdvance | immediate | promote | stageTwo | stageThree | stageFour =>
    exact Finset.Subset.refl _

theorem ActionTrace.funding_available_subset {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {first last : List (Fin m)} {items : List ℝ} {events : List (Action m)}
    (trace : ActionTrace initial capacity ignored ε s first items events t last) :
    t.funding.available ⊆ s.funding.available := by
  induction trace with
  | refl => exact Finset.Subset.refl _
  | next previous op physical ih => exact op.funding_available_subset.trans ih

def FundingRemainder {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : Prop :=
  s.base.table.stage ≠ .one → s.funding.available.card ≤ 2

theorem Operation.preserves_funding_remainder {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (before : FundingRemainder s)
    (gate : (.stageTwo : Action m) ∈ operation.events → s.funding.available.card ≤ 2) :
    FundingRemainder t := by
  have transfer := Finset.card_le_card operation.funding_available_subset
  intro later
  cases operation with
  | stageTwo => exact transfer.trans (gate (List.mem_singleton_self _))
  | stageThree stage => exact transfer.trans (before (by rw [stage]; decide))
  | stageFour stage => exact transfer.trans (before (by rw [stage]; decide))
  | replan | ffPack | ffOpen | mixed | retained | hardPack | hardStart | hardAdvance | immediate | promote | finishFunding =>
    exact transfer.trans (before later)

theorem ActionTrace.preserves_funding_remainder {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {first last : List (Fin m)} {items : List ℝ} {events : List (Action m)}
    (trace : ActionTrace initial capacity ignored ε s first items events t last)
    (before : FundingRemainder s)
    (gate : (.stageTwo : Action m) ∈ events → s.funding.available.card ≤ 2) : FundingRemainder t := by
  induction trace with
  | refl => exact before
  | next previous op physical ih =>
    apply op.preserves_funding_remainder (ih (fun member => gate (List.mem_append_left _ member)))
    intro member
    exact (Finset.card_le_card previous.funding_available_subset).trans (gate (List.mem_append_right _ member))

end BinStretching.RuleOne.Controller


namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Updated.preserves_funding_remainder {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    {before after : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs}
    (update : Updated before after) (bound : FundingRemainder before.state) :
    FundingRemainder after.state :=
  update.2.2.2.preserves_funding_remainder bound (by simp)

theorem AlgorithmStep.preserves_funding_remainder {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest)
    (before : FundingRemainder r.prepared.state) : FundingRemainder t.prepared.state := by
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    apply update.preserves_funding_remainder
    apply trace.preserves_funding_remainder before
    intro member
    have same := List.mem_singleton.mp member
    rw [← same] at bin
    cases bin
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    apply update.preserves_funding_remainder
    apply trace.preserves_funding_remainder before
    intro member
    have actionTwo : action = .stageTwo := by
      rcases eventSpec with rfl | ⟨same, _⟩
      · exact (List.mem_singleton.mp member).symm
      · exact same
    by_cases one : r.prepared.state.base.table.stage = .one
    · exact dispatch_stageOne_funding _ _ _ _ _ _ one (selected.trans actionTwo)
    · exact before one
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    apply update.preserves_funding_remainder
    apply trace.preserves_funding_remainder before
    intro _
    simp only [noSources, Finset.card_empty, Nat.zero_le]

theorem AlgorithmRun.preserves_funding_remainder {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest)
    (before : FundingRemainder r.prepared.state) : FundingRemainder t.prepared.state := by
  induction run with
  | refl => exact before
  | step first later ih => exact ih (first.preserves_funding_remainder before)

theorem Result.funding_remainder {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (later : result.final.prepared.state.base.table.stage ≠ .one) :
    result.final.prepared.state.funding.available.card ≤ 2 := by
  apply result.execution.preserves_funding_remainder _ later
  apply result.initialUpdate.preserves_funding_remainder
  intro notOne
  apply False.elim
  apply notOne
  rw [result.initialBase]
  rfl

theorem Result.source_count_after_stageOne {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (later : result.final.prepared.state.base.table.stage ≠ .one) :
    credit.sources.card ≤ result.final.prepared.state.largeSourceCount +
      (result.final.prepared.state.layout.methods.ff .quarter).state.opened + 2 := by
  have counts := result.final.prepared.run.toMethodRun.funding_counts result.assumptions.admissible
  have remainder := result.funding_remainder later
  omega

end BinStretching.FillUpPolicy
