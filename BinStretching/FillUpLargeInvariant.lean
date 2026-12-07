module

public import BinStretching.FillUpLargeHistory

/-! # Large-item typing for the actual fill-up algorithm -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Updated.preserves_strict_large {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    {before after : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs}
    (update : Updated before after) (large : StrictLarge before.state.layout.methods) :
    StrictLarge after.state.layout.methods :=
  update.2.2.2.preserves_strict_large large (by simp)

theorem AlgorithmStep.preserves_strict_large {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest)
    (large : StrictLarge r.prepared.state.layout.methods) : StrictLarge t.prepared.state.layout.methods := by
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    apply update.preserves_strict_large
    apply trace.preserves_strict_large large
    intro event member charged y hy
    have same : event = action := List.mem_singleton.mp member
    have item : y = x := List.mem_singleton.mp hy
    subst event
    subst y
    apply dispatch_large_strict
    rw [selected]
    exact charged
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    exact update.preserves_strict_large (trace.preserves_strict_large large (by simp))
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    exact update.preserves_strict_large (trace.preserves_strict_large large (by simp))

theorem AlgorithmRun.preserves_strict_large {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest)
    (large : StrictLarge r.prepared.state.layout.methods) : StrictLarge t.prepared.state.layout.methods := by
  induction run with
  | refl => exact large
  | step first later ih => exact ih (first.preserves_strict_large large)

theorem initialMethods_strict_large (m : ℕ) {ε : ℝ} (hε : Admissible ε)
    (β₀ : ℝ) (upper : β₀ ≤ 6 - 6 * ε) : StrictLarge (initialMethods m hε β₀ upper) := by
  constructor
  · intro i x member
    change x ∈ (initialFF m hε .large).state.own i at member
    rw [initialFF_empty] at member
    simp [OrderedFirstFit.initial] at member
  · intro k large x member
    cases k <;> simp [initialMethods, initialHard, HardMethod.initial] at member

theorem Result.strict_large {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder) :
    StrictLarge result.final.prepared.state.layout.methods := by
  apply result.execution.preserves_strict_large
  apply result.initialUpdate.preserves_strict_large
  rw [result.initialMethods]
  exact initialMethods_strict_large _ _ _ _

end BinStretching.FillUpPolicy
