module

public import BinStretching.StartingPhysicalContinuation

/-! # Weight saturation yields a complete physical continuation -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem exists_list_bin_le_twelve {m : ℕ} (positive : 0 < m) (bins : Fin m → List ℝ)
    (volume : (∑ b, (bins b).sum) ≤ 12 * (m : ℝ)) : ∃ b, (bins b).sum ≤ 12 := by
  by_contra none
  push Not at none
  have strict : (∑ _b : Fin m, (12 : ℝ)) < ∑ b, (bins b).sum := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, positive⟩, Finset.mem_univ _⟩
    · intro b _; exact none b
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at strict
  linarith

theorem packingRun_of_small {m : ℕ} {ε : ℝ} (positive : 0 < m)
    (bins : Fin m → List ℝ) (xs : List ℝ)
    (sizes : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 6 - 2 * ε)
    (volume : (∑ b, (bins b).sum) + xs.sum ≤ 12 * (m : ℝ)) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) bins xs final := by
  induction xs generalizing bins with
  | nil => exact ⟨bins, .nil _⟩
  | cons x rest ih =>
    have size := sizes x (by simp)
    have tailSizes : ∀ y ∈ rest, 0 ≤ y ∧ y ≤ 6 - 2 * ε :=
      fun y member => sizes y (List.mem_cons_of_mem _ member)
    have tailNonneg := List.sum_nonneg (fun y member => (tailSizes y member).1)
    have before : (∑ b, (bins b).sum) ≤ 12 * (m : ℝ) := by
      simp only [List.sum_cons] at volume
      linarith [size.1]
    obtain ⟨b, low⟩ := exists_list_bin_le_twelve positive bins before
    have after : (∑ i, ((Function.update bins b (x :: bins b)) i).sum) + rest.sum ≤ 12 * (m : ℝ) := by
      rw [sum_update_list]
      simp only [List.sum_cons] at volume
      linarith
    obtain ⟨final, run⟩ := ih _ tailSizes after
    exact ⟨final, .cons b x size.1 (by linarith [size.2]) run⟩

end BinStretching.Starting
