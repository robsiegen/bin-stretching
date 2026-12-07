module

public import BinStretching.StartingFirstFitPartition

/-! # Physical insertion traces for successful good-situation continuations -/

@[expose] public section

namespace BinStretching.Starting

/-- A physical execution certificate for irreversible item insertions.
The `cons` constructor consumes exactly the first item, adds it to one named
bin with a nonnegativity and capacity check, and continues on the remaining
list. Every other bin is unchanged at that step; no constructor removes,
splits or moves an earlier item. `nil` consumes nothing.

The starting bins may be arbitrary. To infer a bound on ALL final bins,
`PackingRun.capacity` also assumes that the initial bins satisfy that bound.
The main physical theorem starts with empty bins and proves the final bound. -/
inductive PackingRun {m : ℕ} (capacity : Fin m → ℝ) :
    (Fin m → List ℝ) → List ℝ → (Fin m → List ℝ) → Prop
  | nil (bins) : PackingRun capacity bins [] bins
  | cons {bins final : Fin m → List ℝ} {rest : List ℝ} (b : Fin m) (x : ℝ)
      (nonneg : 0 ≤ x) (fits : (bins b).sum + x ≤ capacity b)
      (later : PackingRun capacity (Function.update bins b (x :: bins b)) rest final) :
      PackingRun capacity bins (x :: rest) final

theorem items_update_insert {m : ℕ} (bins : Fin m → List ℝ) (b : Fin m) (x : ℝ) :
    (items (Function.update bins b (x :: bins b))).Perm (x :: items bins) :=
  RuleOne.flatMap_update_insert Finset.univ.toList bins b x (Finset.nodup_toList _) (by simp)

theorem PackingRun.items {m : ℕ} {capacity : Fin m → ℝ} {bins final : Fin m → List ℝ} {xs : List ℝ}
    (run : PackingRun capacity bins xs final) : (Starting.items final).Perm (xs ++ Starting.items bins) := by
  induction run with
  | nil => simp
  | @cons bins final rest b x nonneg fits later ih =>
    exact ih.trans (((items_update_insert bins b x).append_left rest).trans List.perm_middle)

theorem PackingRun.capacity {m : ℕ} {capacity : Fin m → ℝ} {bins final : Fin m → List ℝ} {xs : List ℝ}
    (run : PackingRun capacity bins xs final) (before : ∀ b, (bins b).sum ≤ capacity b) :
    ∀ b, (final b).sum ≤ capacity b := by
  induction run with
  | nil => exact before
  | cons b x nonneg fits later ih =>
    apply ih
    intro i
    by_cases same : i = b
    · subst i; simpa only [Function.update_self, List.sum_cons, add_comm] using fits
    · simpa only [Function.update_of_ne same] using before i

theorem PackingRun.nonneg {m : ℕ} {capacity : Fin m → ℝ} {bins final : Fin m → List ℝ} {xs : List ℝ}
    (run : PackingRun capacity bins xs final) (before : ∀ b x, x ∈ bins b → 0 ≤ x) :
    ∀ b x, x ∈ final b → 0 ≤ x := by
  induction run with
  | nil => exact before
  | cons b x nonneg fits later ih =>
    apply ih
    intro i y member
    by_cases same : i = b
    · subst i
      simp only [Function.update_self, List.mem_cons] at member
      rcases member with rfl | old
      · exact nonneg
      · exact before b y old
    · exact before i y (by simpa only [Function.update_of_ne same] using member)

theorem FirstFitRun.physical {m v : ℕ} {capacity : ℝ} (index : Fin v → Fin m)
    (injective : Function.Injective index) (initial : Fin v → ℝ)
    {added final : Fin v → List ℝ} {xs : List ℝ}
    (run : BinStretching.FirstFitRun (fun i => capacity - initial i) added xs final)
    (physical : Fin m → List ℝ)
    (upper : ∀ i, (physical (index i)).sum ≤ initial i + (added i).sum) :
    ∃ finalPhysical, PackingRun (fun _ => capacity) physical xs finalPhysical ∧
      ∀ i, (finalPhysical (index i)).sum ≤ initial i + (final i).sum := by
  induction run generalizing physical with
  | nil => exact ⟨physical, .nil _, upper⟩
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
    obtain ⟨finalPhysical, physicalRun, bound⟩ := ih _ after
    exact ⟨finalPhysical, .cons (index j) x nonneg physicalFits physicalRun, bound⟩

end BinStretching.Starting
