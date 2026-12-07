module

public import BinStretching.FirstFitExactPhysical

/-! # A canonical physical projection of the live-bin contents -/

@[expose] public section

namespace BinStretching.Starting

noncomputable def projectPhysical {m v : ℕ} (index : Fin v ↪ Fin m)
    (base : Fin m → List ℝ) (added : Fin v → List ℝ) (b : Fin m) : List ℝ := by
  classical
  exact if present : ∃ i, index i = b then added (Classical.choose present) ++ base b else base b

theorem projectPhysical_locations {m v : ℕ} (index : Fin v ↪ Fin m)
    (base : Fin m → List ℝ) (added : Fin v → List ℝ) (i : Fin v) :
    projectPhysical index base added (index i) = added i ++ base (index i) := by
  have present : ∃ j, index j = index i := ⟨i, rfl⟩
  have same : Classical.choose present = i := index.injective (Classical.choose_spec present)
  simp only [projectPhysical, dite_eq_left present, same]

theorem projectPhysical_outside {m v : ℕ} (index : Fin v ↪ Fin m)
    (base : Fin m → List ℝ) (added : Fin v → List ℝ) (b : Fin m)
    (outside : ∀ i, index i ≠ b) : projectPhysical index base added b = base b := by
  have absent : ¬∃ i, index i = b := by simpa using outside
  simp only [projectPhysical, dite_eq_right absent]

theorem projectPhysical_unique {m v : ℕ} (index : Fin v ↪ Fin m)
    (base : Fin m → List ℝ) (added : Fin v → List ℝ) (physical : Fin m → List ℝ)
    (locations : ∀ i, physical (index i) = added i ++ base (index i))
    (outside : ∀ b, (∀ i, index i ≠ b) → physical b = base b) :
    physical = projectPhysical index base added :=
  exact_physical_locations_unique index base added physical _ locations
    (projectPhysical_locations index base added) outside (projectPhysical_outside index base added)

theorem projectPhysical_empty {m v : ℕ} (index : Fin v ↪ Fin m) (base : Fin m → List ℝ) :
    projectPhysical index base (fun _ => []) = base := by
  symm
  exact projectPhysical_unique index base _ base (by simp) (by simp)

theorem projectPhysical_insert {m v : ℕ} (index : Fin v ↪ Fin m)
    (base : Fin m → List ℝ) (added : Fin v → List ℝ) (j : Fin v) (x : ℝ) :
    projectPhysical index base (Function.update added j (x :: added j)) =
      Function.update (projectPhysical index base added) (index j)
        (x :: projectPhysical index base added (index j)) := by
  classical
  symm
  apply projectPhysical_unique
  · intro i
    by_cases same : i = j
    · subst i
      simp only [Function.update_self, projectPhysical_locations, List.cons_append]
    · have different : index i ≠ index j := fun equal => same (index.injective equal)
      simp only [Function.update_of_ne same, Function.update_of_ne different, projectPhysical_locations]
  · intro b excluded
    simp only [Function.update_of_ne (Ne.symm (excluded j)), projectPhysical_outside index base added b excluded]

end BinStretching.Starting
