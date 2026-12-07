module

public import BinStretching.StartingCheckpointUnique

/-! # Weight-saturated continuations leave frozen physical bins untouched -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem exists_assigned_bin_le_twelve {m : ℕ} (positive : 0 < m) (assigned : Fin m → ℝ)
    (volume : (∑ b, assigned b) ≤ 12 * (m : ℝ)) : ∃ b, assigned b ≤ 12 := by
  by_contra none
  push Not at none
  have strict : (∑ _b : Fin m, (12 : ℝ)) < ∑ b, assigned b := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, positive⟩, Finset.mem_univ _⟩
    · intro b _; exact none b
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at strict
  linarith

theorem packingRun_of_small_active {m : ℕ} {ε : ℝ} (positive : 0 < m)
    (bins : Fin m → List ℝ) (assigned : Fin m → ℝ) (frozen : Fin m → Prop) (xs : List ℝ)
    (frozenHigh : ∀ b, frozen b → 12 < assigned b)
    (physicalUpper : ∀ b, ¬frozen b → (bins b).sum ≤ assigned b)
    (sizes : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 6 - 2 * ε)
    (volume : (∑ b, assigned b) + xs.sum ≤ 12 * (m : ℝ)) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) bins xs final ∧ ∀ b, frozen b → final b = bins b := by
  classical
  induction xs generalizing bins assigned with
  | nil => exact ⟨bins, .nil _, fun _ _ => rfl⟩
  | cons x rest ih =>
    have size := sizes x (by simp)
    have tailSizes : ∀ y ∈ rest, 0 ≤ y ∧ y ≤ 6 - 2 * ε :=
      fun y member => sizes y (List.mem_cons_of_mem _ member)
    have tailNonneg := List.sum_nonneg (fun y member => (tailSizes y member).1)
    have before : (∑ b, assigned b) ≤ 12 * (m : ℝ) := by
      simp only [List.sum_cons] at volume
      linarith [size.1]
    obtain ⟨b, low⟩ := exists_assigned_bin_le_twelve positive assigned before
    have active : ¬frozen b := fun frozen => not_lt_of_ge low (frozenHigh b frozen)
    let nextBins := Function.update bins b (x :: bins b)
    let nextAssigned := Function.update assigned b (assigned b + x)
    have nextFrozen : ∀ i, frozen i → 12 < nextAssigned i := by
      intro i old
      have different : i ≠ b := fun same => active (same ▸ old)
      simpa only [nextAssigned, Function.update_of_ne different] using frozenHigh i old
    have nextUpper : ∀ i, ¬frozen i → (nextBins i).sum ≤ nextAssigned i := by
      intro i live
      by_cases same : i = b
      · subst i
        simp only [nextBins, nextAssigned, Function.update_self, List.sum_cons]
        linarith [physicalUpper b active]
      · simpa only [nextBins, nextAssigned, Function.update_of_ne same] using physicalUpper i live
    have nextVolume : (∑ i, nextAssigned i) + rest.sum ≤ 12 * (m : ℝ) := by
      dsimp only [nextAssigned]
      rw [sum_update_value]
      simp only [List.sum_cons] at volume
      linarith
    obtain ⟨final, run, fixed⟩ := ih nextBins nextAssigned nextFrozen nextUpper tailSizes nextVolume
    refine ⟨final, .cons b x size.1 (by linarith [physicalUpper b active, size.2]) run, ?_⟩
    intro i old
    have different : i ≠ b := fun same => active (same ▸ old)
    simpa only [nextBins, Function.update_of_ne different] using fixed i old

theorem Result.weight_future_frozen {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (future : List ℝ)
    (feasible : ListFeasible m (result.consumed ++ future)) (positive : 0 < m)
    (w : ℝ → ℕ) (paper : w = topWeight ε ∨ w = bigWeight ε ∨ w = largeWeight ε)
    (saturated : (result.consumed.map w).sum = 4 * m) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) result.final.physical future final ∧
      (Starting.items final).Perm (result.consumed ++ future) ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ final b → 0 ≤ x) ∧ (∀ b, result.final.tag b = .frozen → final b = result.final.physical b) := by
  have bound := feasible.paper_weight_bound hε w paper
  rw [List.map_append, List.sum_append, saturated] at bound
  have zero : (future.map w).sum = 0 := by omega
  have sizes : ∀ x ∈ future, 0 ≤ x ∧ x ≤ 6 - 2 * ε := by
    intro x member
    have weight := weight_sum_member w member
    rw [zero] at weight
    exact ⟨(feasible.item_bounds x (List.mem_append_right _ member)).1,
      paper_weight_zero_small hε w paper (Nat.eq_zero_of_le_zero weight)⟩
  have volume : (∑ b, result.final.assigned b) + future.sum ≤ 12 * (m : ℝ) := by
    rw [result.history.state.ready.account.2.1, result.history.state.ready.physical.2.2, List.sum_reverse]
    simpa only [List.sum_append] using feasible.volume
  obtain ⟨final, run, frozen⟩ := packingRun_of_small_active positive result.final.physical result.final.assigned
    (fun b => result.final.tag b = .frozen) future
    (fun b tag => by have lower := result.frozen_volume b tag; linarith [hε.1])
    result.history.state.ready.account.2.2 sizes volume
  have guarantees := result.finish_future_guarantees run
  exact ⟨final, run, guarantees.1, guarantees.2.1, guarantees.2.2, frozen⟩

end BinStretching.Starting
