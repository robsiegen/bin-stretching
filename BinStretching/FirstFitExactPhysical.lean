module

public import BinStretching.StartingFirstFitFrozen
public import BinStretching.FirstFitCausality

/-! # Exact physical bin contents for the selected First Fit insertion trace -/

@[expose] public section

namespace BinStretching.Starting

theorem FirstFitRun.physical_exact {m v : ℕ} {capacity : ℝ} (index : Fin v → Fin m)
    (injective : Function.Injective index) (initial : Fin v → ℝ)
    {added final : Fin v → List ℝ} {xs : List ℝ}
    (run : BinStretching.FirstFitRun (fun i => capacity - initial i) added xs final)
    (base physical : Fin m → List ℝ) (upper : ∀ i, (base (index i)).sum ≤ initial i)
    (locations : ∀ i, physical (index i) = added i ++ base (index i))
    (outside : ∀ b, (∀ i, index i ≠ b) → physical b = base b) :
    ∃ finalPhysical, PackingRun (fun _ => capacity) physical xs finalPhysical ∧
      (∀ i, finalPhysical (index i) = final i ++ base (index i)) ∧
      (∀ b, (∀ i, index i ≠ b) → finalPhysical b = base b) := by
  induction run generalizing physical with
  | nil => exact ⟨physical, .nil _, locations, outside⟩
  | @cons added final rest j x nonneg fits first later ih =>
    have physicalFits : (physical (index j)).sum + x ≤ capacity := by
      rw [locations j, List.sum_append]
      linarith [upper j]
    let next := Function.update physical (index j) (x :: physical (index j))
    have nextLocations : ∀ i, next (index i) =
        Function.update added j (x :: added j) i ++ base (index i) := by
      intro i
      by_cases same : i = j
      · subst i
        simp only [next, Function.update_self, locations j, List.cons_append]
      · have different : index i ≠ index j := fun equal => same (injective equal)
        simpa only [next, Function.update_of_ne same, Function.update_of_ne different] using locations i
    have nextOutside : ∀ b, (∀ i, index i ≠ b) → next b = base b := by
      intro b excluded
      simpa only [next, Function.update_of_ne (Ne.symm (excluded j))] using outside b excluded
    obtain ⟨finalPhysical, physicalRun, finalLocations, finalOutside⟩ := ih next nextLocations nextOutside
    exact ⟨finalPhysical, .cons (index j) x nonneg physicalFits physicalRun, finalLocations, finalOutside⟩

theorem FirstFitRun.physical_exact_from_empty {m v : ℕ} {capacity : ℝ}
    (index : Fin v → Fin m) (injective : Function.Injective index) (initial : Fin v → ℝ)
    {final : Fin v → List ℝ} {xs : List ℝ}
    (run : BinStretching.FirstFitRun (fun i => capacity - initial i) (fun _ => []) xs final)
    (physical : Fin m → List ℝ) (upper : ∀ i, (physical (index i)).sum ≤ initial i) :
    ∃ finalPhysical, PackingRun (fun _ => capacity) physical xs finalPhysical ∧
      (∀ i, finalPhysical (index i) = final i ++ physical (index i)) ∧
      (∀ b, (∀ i, index i ≠ b) → finalPhysical b = physical b) :=
  FirstFitRun.physical_exact index injective initial run physical physical upper (by simp) (by simp)

theorem exact_physical_locations_unique {m v : ℕ} (index : Fin v → Fin m)
    (base : Fin m → List ℝ) (added : Fin v → List ℝ) (first second : Fin m → List ℝ)
    (firstLocations : ∀ i, first (index i) = added i ++ base (index i))
    (secondLocations : ∀ i, second (index i) = added i ++ base (index i))
    (firstOutside : ∀ b, (∀ i, index i ≠ b) → first b = base b)
    (secondOutside : ∀ b, (∀ i, index i ≠ b) → second b = base b) : first = second := by
  funext b
  by_cases present : ∃ i, index i = b
  · obtain ⟨i, rfl⟩ := present
    exact (firstLocations i).trans (secondLocations i).symm
  · have excluded : ∀ i, index i ≠ b := by simpa using present
    exact (firstOutside b excluded).trans (secondOutside b excluded).symm

end BinStretching.Starting
