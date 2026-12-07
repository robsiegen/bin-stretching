module

public import BinStretching.OnlineCausalContinuation
public import BinStretching.ExactPhysicalProjection
public import BinStretching.StartingFallbackExactFirstFit

/-! # Uniform causal continuations for all certified First Fit good states -/

@[expose] public section

namespace BinStretching.Starting

open OnlinePacking
open scoped BigOperators

theorem firstFit_canContinue {m v : ℕ} {capacity : ℝ} {past : List ℝ}
    (index : Fin v ↪ Fin m) (initial : Fin v → ℝ) (base : Fin m → List ℝ)
    (upper : ∀ i, (base (index i)).sum ≤ initial i)
    (complete : ∀ future, ListFeasible m (past ++ future) →
      ∃ added, FirstFitRun (fun i => capacity - initial i) (fun _ => []) future added) :
    CanContinue capacity past base := by
  let machine : CertifiedMachine m capacity past := {
    State := Fin v → List ℝ
    physical := projectPhysical index base
    initial := fun _ => []
    valid := fun observed added => FirstFitRun (fun i => capacity - initial i) (fun _ => []) observed added
    initial_valid := .nil _
    progress := by
      intro observed added x previous feasible
      obtain ⟨next, full⟩ := complete (observed ++ [x]) feasible
      have later := previous.prefix_continuation full
      obtain ⟨physical, execution, locations, outside⟩ := FirstFitRun.physical_exact index index.injective
        initial later base (projectPhysical index base added) upper
        (projectPhysical_locations index base added) (projectPhysical_outside index base added)
      have same := projectPhysical_unique index base next physical locations outside
      exact ⟨next, full, same ▸ execution⟩ }
  exact ⟨machine.continuation, projectPhysical_empty index base⟩

theorem Result.firstFitGood_canContinue {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (good : FirstFitGood ε result.final) :
    CanContinue (18 - 2 * ε) result.consumed result.final.physical := by
  let index : Fin (firstFitEligible ε result.final).card ↪ Fin m :=
    ⟨subsetIndex result.final.assigned (firstFitEligible ε result.final), subsetIndex_injective _ _⟩
  have upper : ∀ i, (result.final.physical (index i)).sum ≤ firstFitInitial ε result.final i := by
    intro i
    have bound := (firstFitInitial_bounds result.history.state.ready i).2
    have active : result.final.tag (index i) ≠ .frozen := by
      intro frozen
      have lower := result.frozen_volume _ frozen
      change result.final.assigned (index i) ≤ 8 - 8 * ε at bound
      linarith [hε.1]
    exact result.history.state.ready.account.2.2 _ active
  apply firstFit_canContinue index (firstFitInitial ε result.final) result.final.physical upper
  intro future feasible
  obtain ⟨heavyBins, threshold, heavy⟩ := good
  have average : (12 + (1 - 3 * ε)) * (heavyBins.card : ℝ) ≤ ∑ b ∈ heavyBins, result.final.assigned b := by
    have bound := Finset.sum_le_sum (s := heavyBins) (fun b member => heavy b member)
    simp only [Finset.sum_const, nsmul_eq_mul] at bound
    nlinarith
  exact result.firstFitFor_continuation hε future feasible (1 - 3 * ε)
    (by linarith [hε.2]) heavyBins (fun b member => by have bound := heavy b member; linarith [hε.2])
    average (by convert threshold using 1; ring)

theorem Fallback.Core.firstFitGood_canContinue {m : ℕ} {ε : ℝ} {past : List ℝ} {s : Fallback.State m}
    (core : Fallback.Core ε past s) (hε : Admissible ε) (support : Fallback.Supported ε past s)
    (good : FirstFitGood ε s.raw) : CanContinue (18 - 2 * ε) past s.raw.physical := by
  let index : Fin (firstFitEligible ε s.raw).card ↪ Fin m :=
    ⟨subsetIndex s.raw.assigned (firstFitEligible ε s.raw), subsetIndex_injective _ _⟩
  have upper : ∀ i, (s.raw.physical (index i)).sum ≤ firstFitInitial ε s.raw i := by
    intro i
    have bound := (core.ledger.firstFitInitial_bounds i).2
    have active : s.raw.tag (index i) ≠ .frozen := by
      intro frozen
      have lower := core.ledger.frozen _ frozen
      change s.raw.assigned (index i) ≤ 8 - 8 * ε at bound
      linarith [hε.1]
    exact core.ledger.account.2.2 _ active
  apply firstFit_canContinue index (firstFitInitial ε s.raw) s.raw.physical upper
  intro future feasible
  obtain ⟨added, _, run, _⟩ := core.firstFitGood_frozen hε support feasible good
  exact ⟨added, run⟩

end BinStretching.Starting
