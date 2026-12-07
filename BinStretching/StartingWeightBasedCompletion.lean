module

public import BinStretching.StartingFallbackCompletion

/-! # The weight-based good situation packs the entire feasible suffix -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem FirstFitAvoidingTrace.append {m : ℕ} {ε : ℝ} {s u t : State m} {xs ys : List ℝ}
    (first : FirstFitAvoidingTrace ε s xs u) (second : FirstFitAvoidingTrace ε u ys t) :
    FirstFitAvoidingTrace ε s (xs ++ ys) t := by
  induction first with
  | nil => exact second
  | cons notFirstFit step later ih => exact .cons notFirstFit step (ih second)

theorem Result.firstFitGood_future_frozen {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m (result.consumed ++ future))
    (good : FirstFitGood ε result.final) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) result.final.physical future final ∧
      (∀ b, result.final.tag b = .frozen → final b = result.final.physical b) := by
  obtain ⟨heavyBins, threshold, heavy⟩ := good
  have average : (12 + (1 - 3 * ε)) * (heavyBins.card : ℝ) ≤ ∑ b ∈ heavyBins, result.final.assigned b := by
    have bound := Finset.sum_le_sum (s := heavyBins) (fun b member => heavy b member)
    simp only [Finset.sum_const, nsmul_eq_mul] at bound
    nlinarith
  obtain ⟨final, run, _, _, _, frozen⟩ := result.firstFitFor_frozen hε future feasible (1 - 3 * ε)
    (by linarith [hε.2]) heavyBins (fun b member => by have bound := heavy b member; linarith [hε.2])
    average (by convert threshold using 1; ring)
  exact ⟨final, run, frozen⟩

theorem Result.fallback_certificate {m : ℕ} {ε : ℝ} {past input arrivals : List ℝ}
    (before : Result m ε past) (after : Result m ε input) (hε : Admissible ε)
    (good : WeightBased ε before.final) (execution : FirstFitAvoidingTrace ε before.final arrivals after.final)
    (feasible : ListFeasible m after.consumed) (empty : ¬∃ b, after.final.tag b = .empty)
    (notSaturated : ¬TopSaturated ε after.final) :
    Fallback.Certificate ε after.consumed (Fallback.ofStarting after.final) := by
  have low := execution.no_low hε good.1 before.frozen_volume good.2.1
  have noPairs : tagCount after.final.tag .quarterTwo = 0 := by
    by_contra positive
    have weight := after.consumedResult.top_saturated_of_pairs_no_low_empty hε feasible low empty (Nat.pos_of_ne_zero positive)
    apply notSaturated
    unfold TopSaturated
    rw [after.virtual_weight]
    exact weight
  exact ⟨Fallback.Core.ofResult after hε empty low noPairs (good.1.run execution.trace.run),
    Fallback.Supported.ofResult after hε empty low noPairs,
    Fallback.Reserve.ofResult before after.consumedResult hε good execution feasible empty notSaturated⟩

theorem Result.weightBased_continue {m : ℕ} {ε : ℝ} {past input arrivals : List ℝ}
    (before : Result m ε past) (hε : Admissible ε) (positive : 0 < m) (good : WeightBased ε before.final)
    (current : Result m ε input) (execution : FirstFitAvoidingTrace ε before.final arrivals current.final)
    (future : List ℝ) (feasible : ListFeasible m (current.consumed ++ future)) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) current.final.physical future final ∧
      (∀ b, current.final.tag b = .frozen → final b = current.final.physical b) := by
  classical
  induction future generalizing input arrivals with
  | nil => exact ⟨current.final.physical, .nil _, fun _ _ => rfl⟩
  | cons x rest ih =>
    by_cases firstFit : FirstFitGood ε current.final
    · exact current.firstFitGood_future_frozen hε feasible firstFit
    by_cases saturated : TopSaturated ε current.final
    · have weight : (current.consumed.map (topWeight ε)).sum = 4 * m := by
        rw [← current.virtual_weight]; exact saturated
      obtain ⟨final, run, _, _, _, frozen⟩ := current.weight_future_frozen hε (x :: rest) feasible positive
        (topWeight ε) (Or.inl rfl) weight
      exact ⟨final, run, frozen⟩
    by_cases empty : ∃ b, current.final.tag b = .empty
    · have size := feasible.item_bounds x (by simp)
      obtain ⟨next, step, _⟩ := current.history.state.progress hε size.1 size.2 empty
      let after := current.afterPrescribed hε size.1 next step
      have nextTrace : FirstFitAvoidingTrace ε before.final (arrivals ++ [x]) after.final :=
        execution.append (.cons firstFit step (.nil next))
      have nextFeasible : ListFeasible m (after.consumed ++ rest) := by
        simpa only [after, Result.afterPrescribed, Trace.prefixResult, List.append_assoc, List.singleton_append] using feasible
      obtain ⟨final, later, frozen⟩ := ih after nextTrace nextFeasible
      have physical := (advance_physical_run current.history.state.ready size.1 step).append later
      refine ⟨final, physical, ?_⟩
      intro b fixed
      have preserved := frozenPreserved_advance step b fixed
      exact (frozen b preserved.1).trans preserved.2.1
    · have certificate := before.fallback_certificate current hε good execution feasible.prefix empty saturated
      obtain ⟨final, _, physical, frozen⟩ := certificate.finish_frozen hε positive feasible
      exact ⟨final, physical, frozen⟩

theorem Result.weightBased_future_frozen {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (positive : 0 < m)
    (feasible : ListFeasible m (result.consumed ++ future)) (good : WeightBased ε result.final) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) result.final.physical future final ∧
      (Starting.items final).Perm (result.consumed ++ future) ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ final b → 0 ≤ x) ∧
      (∀ b, result.final.tag b = .frozen → final b = result.final.physical b) := by
  obtain ⟨final, run, frozen⟩ := result.weightBased_continue hε positive good result (.nil _) future feasible
  have guarantees := result.finish_future_guarantees run
  exact ⟨final, run, guarantees.1, guarantees.2.1, guarantees.2.2, frozen⟩

end BinStretching.Starting
