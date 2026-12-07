module

public import BinStretching.FirstFitSorted
public import BinStretching.PackingContents

/-!
# First Fit estimates remain valid with additional items from other types

Only the tracked type must obey First Fit. Other nonnegative items may
be inserted wherever they fit. Rejection witnesses are retained for the
tracked items, while all physical volume counts toward the lower bound.
This separates the useful rejection property from the stronger, generally
false assertion that the whole mixed packing is an ordinary First Fit run.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

inductive MixedFirstFit {m : ℕ} (capacity : Fin m → ℝ) :
    (Fin m → List ℝ) → (Fin m → List ℝ) → Prop
  | empty : MixedFirstFit capacity (fun _ => []) (fun _ => [])
  | tracked {bins own} (previous : MixedFirstFit capacity bins own)
      (j : Fin m) (x : ℝ) (nonneg : 0 ≤ x) (fits : (bins j).sum + x ≤ capacity j)
      (first : ∀ i, i < j → capacity i < (bins i).sum + x) :
      MixedFirstFit capacity (Function.update bins j (x :: bins j)) (Function.update own j (x :: own j))
  | extra {bins own} (previous : MixedFirstFit capacity bins own)
      (j : Fin m) (x : ℝ) (nonneg : 0 ≤ x) (fits : (bins j).sum + x ≤ capacity j) :
      MixedFirstFit capacity (Function.update bins j (x :: bins j)) own

theorem MixedFirstFit.invariants {m : ℕ} {capacity : Fin m → ℝ} {bins own : Fin m → List ℝ}
    (h : MixedFirstFit capacity bins own) (hc : ∀ i, 0 ≤ capacity i) :
    (∀ i, (bins i).sum ≤ capacity i) ∧ (∀ i x, x ∈ bins i → 0 ≤ x) ∧
      (∀ i, List.Sublist (own i) (bins i)) ∧
      (∀ i j, i < j → ∀ x ∈ own j, capacity i < (bins i).sum + x) := by
  induction h with
  | empty => exact ⟨by simpa using hc, by simp, fun _ => List.Sublist.refl _, by simp⟩
  | @tracked bins own previous j x hx fits first ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      by_cases he : i = j
      · subst i; simpa only [Function.update_self, List.sum_cons, add_comm] using fits
      · simpa only [Function.update_of_ne he] using ih.1 i
    · intro i y hy
      by_cases he : i = j
      · subst i
        rw [Function.update_self] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ih.2.1 j y hy
      · rw [Function.update_of_ne he] at hy
        exact ih.2.1 i y hy
    · intro i
      by_cases he : i = j
      · subst i
        simp only [Function.update_self]
        exact (ih.2.2.1 j).cons_cons x
      · simpa only [Function.update_of_ne he] using ih.2.2.1 i
    · intro i l hil y hy
      have hm := firstFit_load_mono bins j x hx i
      by_cases he : l = j
      · subst l
        rw [Function.update_self] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · have hf := first i hil
          linarith
        · have hb := ih.2.2.2 i j hil y hy
          linarith
      · rw [Function.update_of_ne he] at hy
        have hb := ih.2.2.2 i l hil y hy
        linarith
  | @extra bins own previous j x hx fits ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      by_cases he : i = j
      · subst i; simpa only [Function.update_self, List.sum_cons, add_comm] using fits
      · simpa only [Function.update_of_ne he] using ih.1 i
    · intro i y hy
      by_cases he : i = j
      · subst i
        rw [Function.update_self] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ih.2.1 j y hy
      · rw [Function.update_of_ne he] at hy
        exact ih.2.1 i y hy
    · intro i
      by_cases he : i = j
      · subst i
        rw [Function.update_self]
        exact (ih.2.2.1 j).cons x
      · simpa only [Function.update_of_ne he] using ih.2.2.1 i
    · intro i l hil y hy
      have hm := firstFit_load_mono bins j x hx i
      have hb := ih.2.2.2 i l hil y hy
      linarith




end BinStretching
