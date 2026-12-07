module

public import BinStretching.Weights
public import Mathlib.Algebra.BigOperators.Fin

/-!
# First Fit: the last-bin block estimate

This file proves the numerical core of `lem:FFk+1` and defines finite First
Fit executions. It checks that every reachable packing satisfies the
final-load rejection property used by the numerical lemma. Bin contents
are stored in reverse arrival order, preserving multiplicities.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

/-- Reachability by ordinary First Fit, with a fixed ordered collection of
bins. This relation includes only successful placement steps. -/
inductive FirstFitReachable {m : ℕ} (capacity : Fin m → ℝ) :
    (Fin m → List ℝ) → Prop
  | empty : FirstFitReachable capacity (fun _ => [])
  | step {bins : Fin m → List ℝ} (j : Fin m) (x : ℝ)
      (previous : FirstFitReachable capacity bins)
      (nonneg : 0 ≤ x)
      (fits : (bins j).sum + x ≤ capacity j)
      (first : ∀ i, i < j → capacity i < (bins i).sum + x) :
      FirstFitReachable capacity (Function.update bins j (x :: bins j))

theorem firstFit_load_mono {m : ℕ} (bins : Fin m → List ℝ) (j : Fin m)
    (x : ℝ) (hx : 0 ≤ x) (i : Fin m) :
    (bins i).sum ≤ ((Function.update bins j (x :: bins j)) i).sum := by
  by_cases hi : i = j
  · subst i
    simp only [Function.update_self, List.sum_cons]
    linarith
  · simp [Function.update_of_ne hi]

/-- The operational First Fit rule implies the final-load rejection property. -/
theorem FirstFitReachable.rejection {m : ℕ} {capacity : Fin m → ℝ}
    {bins : Fin m → List ℝ} (h : FirstFitReachable capacity bins) :
    ∀ i j, i < j → ∀ x ∈ bins j, capacity i < (bins i).sum + x := by
  induction h with
  | empty => simp
  | @step bins chosen x previous hx hfit hfirst ih =>
    intro i j hij y hy
    have hmono := firstFit_load_mono bins chosen x hx i
    by_cases hj : j = chosen
    · subst j
      have hi : i ≠ chosen := ne_of_lt hij
      simp only [Function.update_self, List.mem_cons] at hy
      rcases hy with rfl | hy
      · simpa only [Function.update_of_ne hi] using hfirst i hij
      · have hp := ih i chosen hij y hy
        linarith
    · have hy' : y ∈ bins j := by simpa only [Function.update_of_ne hj] using hy
      have hp := ih i j hij y hy'
      linarith

theorem FirstFitReachable.capacity_bound {m : ℕ} {capacity : Fin m → ℝ}
    {bins : Fin m → List ℝ} (h : FirstFitReachable capacity bins)
    (hc : ∀ i, 0 ≤ capacity i) : ∀ i, (bins i).sum ≤ capacity i := by
  induction h with
  | empty => simpa using hc
  | @step bins chosen x previous hx hfit hfirst ih =>
    intro i
    by_cases hi : i = chosen
    · subst i
      simpa only [Function.update_self, List.sum_cons, add_comm] using hfit
    · simpa only [Function.update_of_ne hi] using ih i

theorem FirstFitReachable.item_nonneg {m : ℕ} {capacity : Fin m → ℝ}
    {bins : Fin m → List ℝ} (h : FirstFitReachable capacity bins) :
    ∀ i, ∀ x ∈ bins i, 0 ≤ x := by
  induction h with
  | empty => simp
  | @step bins chosen x previous hx hfit hfirst ih =>
    intro i y hy
    by_cases hi : i = chosen
    · subst i
      simp only [Function.update_self, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact ih chosen y hy
    · exact ih i y (by simpa only [Function.update_of_ne hi] using hy)

/-- `lem:FFk+1`, from the final-load rejection property.
`α` indexes the earlier bins and `β` the items in the last bin. The last
bin contains at least as many items as there are earlier bins. -/
theorem firstFit_block_bound {α β : Type*} [Fintype α] [Fintype β]
    (capacity load : α → ℝ) (lastItem : β → ℝ)
    (hload : ∀ b, load b ≤ capacity b)
    (hsize : ∀ i, 0 ≤ lastItem i)
    (hcount : Fintype.card α ≤ Fintype.card β)
    (hreject : ∀ b i, capacity b < load b + lastItem i) :
    (∑ b, capacity b) ≤ (∑ b, load b) + ∑ i, lastItem i := by
  classical
  by_cases hn : (Finset.univ : Finset α).Nonempty
  · have ha : 0 < (Fintype.card α : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card α from by simpa using Finset.card_pos.mpr hn)
    have hc : (Fintype.card α : ℝ) ≤ Fintype.card β := by exact_mod_cast hcount
    have hr : 0 ≤ ∑ b, (capacity b - load b) :=
      Finset.sum_nonneg fun b _ => sub_nonneg.mpr (hload b)
    have hp : (Fintype.card β : ℝ) * (∑ b, (capacity b - load b)) ≤
        (Fintype.card α : ℝ) * (∑ i, lastItem i) := by
      calc
        (Fintype.card β : ℝ) * (∑ b, (capacity b - load b)) =
            ∑ b, ∑ _i : β, (capacity b - load b) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
        _ ≤ ∑ _b : α, ∑ i, lastItem i := by
          apply Finset.sum_le_sum
          intro b _
          apply Finset.sum_le_sum
          intro i _
          exact le_of_lt (by linarith [hreject b i])
        _ = (Fintype.card α : ℝ) * (∑ i, lastItem i) := by simp
    have hm := mul_le_mul_of_nonneg_right hc hr
    have hbound : (∑ b, (capacity b - load b)) ≤ ∑ i, lastItem i := by
      by_contra hnot
      exact (not_lt_of_ge (hm.trans hp))
        (mul_lt_mul_of_pos_left (lt_of_not_ge hnot) ha)
    rw [Finset.sum_sub_distrib] at hbound
    linarith
  · have he : (Finset.univ : Finset α) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simpa [he] using (Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset β)) => hsize i))


/-- The scaled ratio, at the explicit parameter used in the paper. This
checks the arithmetic only, not the algorithm's competitive guarantee. -/
theorem ratio_at_one_over_33 : ((18 - 2 * (1 / 33 : ℝ)) / 12) = 148 / 99 := by
  norm_num


end BinStretching
