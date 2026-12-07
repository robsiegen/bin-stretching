module

public import BinStretching.StartingFrozenContinuation

/-! # Physical First Fit leaves every excluded bin untouched -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem FirstFitRun.physical_untouched {m v : ℕ} {capacity : ℝ} (index : Fin v → Fin m)
    (injective : Function.Injective index) (initial : Fin v → ℝ)
    {added final : Fin v → List ℝ} {xs : List ℝ}
    (run : BinStretching.FirstFitRun (fun i => capacity - initial i) added xs final)
    (physical : Fin m → List ℝ)
    (upper : ∀ i, (physical (index i)).sum ≤ initial i + (added i).sum) :
    ∃ finalPhysical, PackingRun (fun _ => capacity) physical xs finalPhysical ∧
      (∀ i, (finalPhysical (index i)).sum ≤ initial i + (final i).sum) ∧
      (∀ b, (∀ i, index i ≠ b) → finalPhysical b = physical b) := by
  induction run generalizing physical with
  | nil => exact ⟨physical, .nil _, upper, fun _ _ => rfl⟩
  | @cons added final rest j x nonneg fits first later ih =>
    have physicalFits : (physical (index j)).sum + x ≤ capacity := by
      have bound := upper j; linarith
    have after : ∀ i, ((Function.update physical (index j) (x :: physical (index j))) (index i)).sum ≤
        initial i + (Function.update added j (x :: added j) i).sum := by
      intro i
      by_cases same : i = j
      · subst i
        simp only [Function.update_self, List.sum_cons]
        linarith [upper j]
      · have different : index i ≠ index j := fun eq => same (injective eq)
        simpa only [Function.update_of_ne same, Function.update_of_ne different] using upper i
    obtain ⟨finalPhysical, physicalRun, bound, fixed⟩ := ih _ after
    refine ⟨finalPhysical, .cons (index j) x nonneg physicalFits physicalRun, bound, ?_⟩
    intro b outside
    simpa only [Function.update_of_ne (Ne.symm (outside j))] using fixed b outside

theorem Result.firstFitFor_frozen {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (future : List ℝ) (feasible : ListFeasible m (result.consumed ++ future))
    (α : ℝ) (positive : 0 < α)
    (heavyBins : Finset (Fin m)) (heavy : ∀ b ∈ heavyBins, 12 ≤ result.final.assigned b)
    (average : (12 + α) * (heavyBins.card : ℝ) ≤ ∑ b ∈ heavyBins, result.final.assigned b)
    (threshold : (3 + ε) / (3 + ε + α) * (m : ℝ) + 4 ≤ heavyBins.card) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) result.final.physical future final ∧
      (Starting.items final).Perm (result.consumed ++ future) ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ final b → 0 ≤ x) ∧ (∀ b, result.final.tag b = .frozen → final b = result.final.physical b) := by
  obtain ⟨added, run⟩ := result.firstFitFor_continuation hε future feasible α positive heavyBins heavy average threshold
  have active : ∀ i, result.final.tag (subsetIndex result.final.assigned (firstFitEligible ε result.final) i) ≠ .frozen := by
    intro i frozen
    have lower := result.frozen_volume _ frozen
    have bound := (firstFitInitial_bounds result.history.state.ready i).2
    change result.final.assigned (subsetIndex result.final.assigned (firstFitEligible ε result.final) i) ≤ 8 - 8 * ε at bound
    linarith [hε.1]
  have upper : ∀ i, (result.final.physical (subsetIndex result.final.assigned (firstFitEligible ε result.final) i)).sum ≤
      firstFitInitial ε result.final i + ((fun _ => []) i : List ℝ).sum := by
    intro i
    simpa only [List.sum_nil, add_zero, firstFitInitial] using result.history.state.ready.account.2.2 _ (active i)
  obtain ⟨final, physical, _, fixed⟩ := FirstFitRun.physical_untouched _ (subsetIndex_injective _ _)
    (firstFitInitial ε result.final) run result.final.physical upper
  have guarantees := result.finish_future_guarantees physical
  refine ⟨final, physical, guarantees.1, guarantees.2.1, guarantees.2.2, ?_⟩
  intro b frozen
  apply fixed b
  intro i same
  exact active i (same.symm ▸ frozen)

theorem Result.simpleFillUp_future_frozen {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (future : List ℝ) (feasible : ListFeasible m (result.consumed ++ future))
    (good : SimpleFillUp ε result.final) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) result.final.physical future final ∧
      (Starting.items final).Perm (result.consumed ++ future) ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ final b → 0 ≤ x) ∧ (∀ b, result.final.tag b = .frozen → final b = result.final.physical b) := by
  apply result.firstFitFor_frozen hε future feasible (1 - 3 * ε) (by linarith [hε.2])
    (selected result.final.tag Tag.completeBin)
  · intro b member
    have bound := good.2 b (by simpa [selected] using member)
    linarith [hε.2]
  · have bound := Finset.sum_le_sum (s := selected result.final.tag Tag.completeBin)
      (fun b member => good.2 b (by simpa [selected] using member))
    simp only [Finset.sum_const, nsmul_eq_mul] at bound
    nlinarith
  · rw [selected_card]
    have denominator : 3 + ε + (1 - 3 * ε) = 4 - 2 * ε := by ring
    simpa only [DenseComplete, denominator] using good.1

end BinStretching.Starting
