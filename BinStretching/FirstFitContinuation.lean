module

public import BinStretching.FirstFitCase

/-!
# Packing an entire First Fit continuation

`FirstFitRun` records every item of a given finite continuation in arrival
order. Together with reachability and volume conservation, it prevents a
no-failure statement from silently discarding items. The good-situation
theorem uses the explicit partitioned configuration from `FirstFitCase`.
The starting-phase classification supplies this configuration.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

inductive FirstFitRun {v : ℕ} (capacity : Fin v → ℝ) :
    (Fin v → List ℝ) → List ℝ → (Fin v → List ℝ) → Prop
  | nil (bins) : FirstFitRun capacity bins [] bins
  | cons {bins final : Fin v → List ℝ} {xs : List ℝ} (j : Fin v) (x : ℝ)
      (nonneg : 0 ≤ x) (fits : (bins j).sum + x ≤ capacity j)
      (first : ∀ i, i < j → capacity i < (bins i).sum + x)
      (rest : FirstFitRun capacity (Function.update bins j (x :: bins j)) xs final) :
      FirstFitRun capacity bins (x :: xs) final

theorem FirstFitRun.reachable {v : ℕ} {capacity : Fin v → ℝ}
    {bins final : Fin v → List ℝ} {xs : List ℝ}
    (run : FirstFitRun capacity bins xs final) (h : FirstFitReachable capacity bins) :
    FirstFitReachable capacity final := by
  induction run with
  | nil => exact h
  | cons j x hx hfit hfirst rest ih =>
    exact ih (FirstFitReachable.step j x h hx hfit hfirst)

/-- Updating one list increases any additive list measure by the measure
of its new item. This is used for both real volume and natural top counts. -/
theorem sum_insert_measure {v : ℕ} {M : Type*} [AddCommMonoid M]
    (measure : List ℝ → M) (bins : Fin v → List ℝ) (j : Fin v) (x : ℝ)
    (a : M) (ha : measure (x :: bins j) = a + measure (bins j)) :
    (∑ i, measure (Function.update bins j (x :: bins j) i)) =
      a + ∑ i, measure (bins i) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have he : (∑ i ∈ Finset.univ.erase j,
      measure (Function.update bins j (x :: bins j) i)) =
      ∑ i ∈ Finset.univ.erase j, measure (bins i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [he, Function.update_self, ha]
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin v)) (fun i => measure (bins i))
    (Finset.mem_univ j)]
  ac_rfl

theorem sum_insert_load {v : ℕ} (initial : Fin v → ℝ)
    (bins : Fin v → List ℝ) (j : Fin v) (x : ℝ) :
    (∑ i, (initial i + (Function.update bins j (x :: bins j) i).sum)) =
      x + ∑ i, (initial i + (bins i).sum) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_insert_measure List.sum bins j x x (List.sum_cons ..)]
  ring

theorem FirstFitRun.volume {v : ℕ} {capacity : Fin v → ℝ}
    {bins final : Fin v → List ℝ} {xs : List ℝ}
    (run : FirstFitRun capacity bins xs final) (initial : Fin v → ℝ) :
    (∑ i, (initial i + (final i).sum)) =
      (∑ i, (initial i + (bins i).sum)) + xs.sum := by
  induction run with
  | nil => simp
  | cons j x hx hfit hfirst rest ih =>
    rw [ih, sum_insert_load, List.sum_cons]
    ring

/-- If some bin fits, there is a first bin that fits in the fixed order. -/
theorem exists_first_fit {v : ℕ} (capacity : Fin v → ℝ)
    (bins : Fin v → List ℝ) (x : ℝ)
    (hex : ∃ j, (bins j).sum + x ≤ capacity j) :
    ∃ j, (bins j).sum + x ≤ capacity j ∧
      ∀ i, i < j → capacity i < (bins i).sum + x := by
  classical
  let fitting := Finset.univ.filter (fun j => (bins j).sum + x ≤ capacity j)
  have hne : fitting.Nonempty := by
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, by simp [fitting, hj]⟩
  refine ⟨fitting.min' hne, (Finset.mem_filter.mp (Finset.min'_mem fitting hne)).2, ?_⟩
  intro i hi
  by_contra hn
  have hmem : i ∈ fitting := by simp [fitting, le_of_not_gt hn]
  exact not_lt_of_ge (Finset.min'_le fitting i hmem) hi

theorem topCount_cons (ε x : ℝ) (xs : List ℝ) :
    topCount ε (x :: xs) = (if 10 + 6 * ε < x then 1 else 0) + topCount ε xs := by
  classical
  by_cases hx : 10 + 6 * ε < x <;> simp [topCount, hx, Nat.add_comm]

/-- Every finite continuation obeying the volume and top-item budgets
can be packed by First Fit in the eligible bins. All budgets include the
entire continuation, so this is not conditional on future successful steps. -/
theorem firstFit_good_situation_continuation {v : ℕ} {ε : ℝ} (hε : Admissible ε)
    (α : ℝ) (hα : 0 < α) (m f r : ℕ) (hcount : m = f + r + v)
    (heavy other : ℝ)
    (hheavy : (12 + α) * (f : ℝ) ≤ heavy)
    (hother : (9 - ε) * (r : ℝ) - 2 * (1 + 7 * ε) ≤ other)
    (hthreshold : (3 + ε) / (3 + ε + α) * (m : ℝ) + 4 ≤ (f : ℝ))
    (initial : Fin v → ℝ) (hinitial : ∀ i, 0 ≤ initial i)
    (hmax : ∀ i, initial i ≤ 8 - 8 * ε) (horder : Antitone initial)
    (bins : Fin v → List ℝ)
    (h : FirstFitReachable (fun i => 18 - 2 * ε - initial i) bins)
    (xs : List ℝ) (hsize : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 12)
    (hvolume : heavy + other + (∑ i, (initial i + (bins i).sum)) + xs.sum ≤ 12 * (m : ℝ))
    (htop : (∑ i, topCount ε (bins i)) + topCount ε xs ≤ (lowBins ε initial).card) :
    ∃ final, FirstFitRun (fun i => 18 - 2 * ε - initial i) bins xs final := by
  classical
  induction xs generalizing bins with
  | nil => exact ⟨bins, FirstFitRun.nil bins⟩
  | cons x xs ih =>
    have hx := hsize x (by simp)
    have htail : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 12 := fun y hy => hsize y (by simp [hy])
    have htailvol : 0 ≤ xs.sum := List.sum_nonneg (fun y hy => (htail y hy).1)
    have hcurrent : heavy + other + (∑ i, (initial i + (bins i).sum)) ≤ 12 * (m : ℝ) := by
      simp only [List.sum_cons] at hvolume
      linarith
    have htopcurrent : (∑ i, topCount ε (bins i)) +
        (if 10 + 6 * ε < x then 1 else 0) ≤ (lowBins ε initial).card := by
      rw [topCount_cons] at htop
      omega
    obtain ⟨j, hfit, hfirst⟩ := exists_first_fit
      (fun i => 18 - 2 * ε - initial i) bins x (by
        obtain ⟨j, hj⟩ := firstFit_good_situation hε α hα m f r hcount heavy other
          hheavy hother hthreshold initial bins hinitial hmax horder h hcurrent x hx.2 htopcurrent
        exact ⟨j, by linarith⟩)
    have hnew := FirstFitReachable.step j x h hx.1 hfit hfirst
    have hnewvolume : heavy + other +
        (∑ i, (initial i + (Function.update bins j (x :: bins j) i).sum)) + xs.sum ≤ 12 * (m : ℝ) := by
      rw [sum_insert_load]
      simp only [List.sum_cons] at hvolume
      linarith
    have hnewtop : (∑ i, topCount ε (Function.update bins j (x :: bins j) i)) +
        topCount ε xs ≤ (lowBins ε initial).card := by
      rw [sum_insert_measure (topCount ε) bins j x _ (topCount_cons ε x (bins j))]
      rw [topCount_cons] at htop
      omega
    obtain ⟨final, hrun⟩ := ih _ hnew htail hnewvolume hnewtop
    exact ⟨final, FirstFitRun.cons j x hx.1 hfit hfirst hrun⟩

/-- Any run in these residual capacities leaves every eligible bin within
the online capacity. Its contents contain all items recorded by the run. -/
theorem FirstFitRun.online_capacity {v : ℕ} {ε : ℝ} (hε : Admissible ε)
    (initial : Fin v → ℝ) (hmax : ∀ i, initial i ≤ 8 - 8 * ε)
    {bins final : Fin v → List ℝ} {xs : List ℝ}
    (h : FirstFitReachable (fun i => 18 - 2 * ε - initial i) bins)
    (run : FirstFitRun (fun i => 18 - 2 * ε - initial i) bins xs final) :
    ∀ i, initial i + (final i).sum ≤ 18 - 2 * ε := by
  have hc : ∀ i, 0 ≤ 18 - 2 * ε - initial i := by
    intro i
    linarith [hmax i, hε.1]
  intro i
  have hb := (run.reachable h).capacity_bound hc i
  linarith

end BinStretching
