module

public import BinStretching.StartingCheckpoint

/-! # Good-situation continuations from an arbitrary certified prefix -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem Result.firstFit_future {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (future : List ℝ) (feasible : ListFeasible m (result.consumed ++ future))
    (α : ℝ) (positive : 0 < α)
    (heavy : ∀ b, (result.final.tag b).completeBin = true → 12 ≤ result.final.assigned b)
    (average : (12 + α) * (count result.final.tag Tag.completeBin : ℝ) ≤
      ∑ b ∈ selected result.final.tag Tag.completeBin, result.final.assigned b)
    (threshold : (3 + ε) / (3 + ε + α) * (m : ℝ) + 4 ≤ count result.final.tag Tag.completeBin) :
    ∃ final,
      FirstFitRun (fun i => 18 - 2 * ε - firstFitInitial ε result.final i)
        (fun _ => []) future final ∧
      (∀ i, firstFitInitial ε result.final i + (final i).sum ≤ 18 - 2 * ε) ∧
      (∑ b ∈ selected result.final.tag Tag.completeBin, result.final.assigned b) +
        (∑ i, firstFitOther ε result.final i) +
        (∑ i, (firstFitInitial ε result.final i + (final i).sum)) = (result.consumed ++ future).sum := by
  have ready := result.history.state.ready
  have assigned : (∑ b, result.final.assigned b) = result.consumed.sum := by
    simpa only [List.sum_reverse] using ready.account.2.1.trans ready.physical.2.2
  have prefixVolume := assigned.symm.trans (firstFit_partition_volume hε heavy)
  have top := result.consumedResult.top_threat_assigned hε feasible.prefix
  rw [← firstFitInitial_low_complement hε] at top
  obtain ⟨final, run, capacity, volume⟩ := firstFit_case hε α positive m
    (count result.final.tag Tag.completeBin) (firstFit_partition_count hε heavy)
    (∑ b ∈ selected result.final.tag Tag.completeBin, result.final.assigned b) average
    (firstFitOther ε result.final) (firstFitOther_lower ε result.final)
    (firstFitOther_exceptions ready hε result.exactBins result.history.state.middle) threshold
    (firstFitInitial ε result.final) (fun i => (firstFitInitial_bounds ready i).1)
    (fun i => (firstFitInitial_bounds ready i).2) (firstFitInitial_decreasing ε result.final)
    result.consumed future feasible prefixVolume top
  exact ⟨final, run, capacity, volume⟩

theorem Result.finish_future_guarantees {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) {future : List ℝ} {final : Fin m → List ℝ}
    (run : PackingRun (fun _ => 18 - 2 * ε) result.final.physical future final) :
    (Starting.items final).Perm (result.consumed ++ future) ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ final b → 0 ≤ x) := by
  refine ⟨?_, run.capacity result.capacity, run.nonneg result.history.state.ready.physical.1⟩
  exact run.items.trans ((result.items.append_left future).trans List.perm_append_comm)

theorem Result.firstFit_future_physical {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (future : List ℝ) (feasible : ListFeasible m (result.consumed ++ future))
    (α : ℝ) (positive : 0 < α)
    (heavy : ∀ b, (result.final.tag b).completeBin = true → 12 ≤ result.final.assigned b)
    (average : (12 + α) * (count result.final.tag Tag.completeBin : ℝ) ≤
      ∑ b ∈ selected result.final.tag Tag.completeBin, result.final.assigned b)
    (threshold : (3 + ε) / (3 + ε + α) * (m : ℝ) + 4 ≤ count result.final.tag Tag.completeBin) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) result.final.physical future final ∧
      (Starting.items final).Perm (result.consumed ++ future) ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ final b → 0 ≤ x) := by
  obtain ⟨added, run, _, _⟩ := result.firstFit_future hε future feasible α positive heavy average threshold
  have upper : ∀ i, (result.final.physical (subsetIndex result.final.assigned (firstFitEligible ε result.final) i)).sum ≤
      firstFitInitial ε result.final i + ((fun _ => []) i : List ℝ).sum := by
    intro i
    let b := subsetIndex result.final.assigned (firstFitEligible ε result.final) i
    have bound := (firstFitInitial_bounds result.history.state.ready i).2
    have active : result.final.tag b ≠ .frozen := by
      intro frozen
      have lower := result.frozen_volume b frozen
      change result.final.assigned b ≤ 8 - 8 * ε at bound
      linarith [hε.1]
    simpa only [List.sum_nil, add_zero, firstFitInitial, b] using result.history.state.ready.account.2.2 b active
  obtain ⟨final, physical, _⟩ := FirstFitRun.physical _ (subsetIndex_injective _ _)
    (firstFitInitial ε result.final) run result.final.physical upper
  exact ⟨final, physical, result.finish_future_guarantees physical⟩

theorem Result.simpleFillUp_future_physical {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (future : List ℝ) (feasible : ListFeasible m (result.consumed ++ future))
    (heavy : ∀ b, (result.final.tag b).completeBin = true → 13 - 3 * ε ≤ result.final.assigned b)
    (threshold : (3 + ε) / (4 - 2 * ε) * (m : ℝ) + 4 ≤ count result.final.tag Tag.completeBin) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) result.final.physical future final ∧
      (Starting.items final).Perm (result.consumed ++ future) ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ final b → 0 ≤ x) := by
  apply result.firstFit_future_physical hε future feasible (1 - 3 * ε) (by linarith [hε.2])
    (fun b complete => by have bound := heavy b complete; linarith [hε.2])
  · have bound := Finset.sum_le_sum (s := selected result.final.tag Tag.completeBin)
      (fun b member => heavy b (by simpa [selected] using member))
    simp only [Finset.sum_const, nsmul_eq_mul, selected_card] at bound
    nlinarith
  · convert threshold using 1; ring

theorem Result.weight_future_physical {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (future : List ℝ)
    (feasible : ListFeasible m (result.consumed ++ future)) (positive : 0 < m)
    (w : ℝ → ℕ) (paper : w = topWeight ε ∨ w = bigWeight ε ∨ w = largeWeight ε)
    (saturated : (result.consumed.map w).sum = 4 * m) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) result.final.physical future final ∧
      (Starting.items final).Perm (result.consumed ++ future) ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ final b → 0 ≤ x) := by
  have bound := feasible.paper_weight_bound hε w paper
  rw [List.map_append, List.sum_append, saturated] at bound
  have zero : (future.map w).sum = 0 := by omega
  have sizes : ∀ x ∈ future, 0 ≤ x ∧ x ≤ 6 - 2 * ε := by
    intro x member
    have weight := weight_sum_member w member
    rw [zero] at weight
    exact ⟨(feasible.item_bounds x (List.mem_append_right _ member)).1,
      paper_weight_zero_small hε w paper (Nat.eq_zero_of_le_zero weight)⟩
  have volume : (∑ b, (result.final.physical b).sum) + future.sum ≤ 12 * (m : ℝ) := by
    have total := feasible.volume
    rw [List.sum_append] at total
    simpa only [result.history.state.ready.physical.2.2, List.sum_reverse] using total
  obtain ⟨final, run⟩ := packingRun_of_small positive result.final.physical future sizes volume
  exact ⟨final, run, result.finish_future_guarantees run⟩

end BinStretching.Starting
