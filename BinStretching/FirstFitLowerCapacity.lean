module

public import BinStretching.MixedFirstFit

/-!
# First Fit lower bounds do not require upper bounds on the observed loads

A bin already exceeding its comparison capacity only helps the volume
estimate. This permits capped comparison capacities, even when actual
capacities are not ordered above the cap.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

theorem firstFit_block_bound_unbounded {α β : Type*} [Fintype α] [Fintype β]
    (capacity load : α → ℝ) (lastItem : β → ℝ)
    (hsize : ∀ i, 0 ≤ lastItem i) (hcount : Fintype.card α ≤ Fintype.card β)
    (hreject : ∀ b i, capacity b < load b + lastItem i) :
    (∑ b, capacity b) ≤ (∑ b, load b) + ∑ i, lastItem i := by
  classical
  obtain ⟨f : α ↪ β⟩ := Function.Embedding.nonempty_of_card_le hcount
  have selected : (∑ b, lastItem (f b)) ≤ ∑ i, lastItem i := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => hsize i)
  calc
    _ ≤ ∑ b, (load b + lastItem (f b)) :=
      Finset.sum_le_sum (fun b _ => (hreject b (f b)).le)
    _ = (∑ b, load b) + ∑ b, lastItem (f b) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl selected

theorem mixed_sorted_unbounded (k v : ℕ) (capacity load : ℕ → ℝ) (own : ℕ → List ℝ)
    (hnonneg : ∀ i, i < v → 0 ≤ load i)
    (hown : ∀ i, i < v → (own i).sum ≤ load i)
    (hsize : ∀ i, i < v → ∀ x ∈ own i, 0 ≤ x)
    (hmono : ∀ i j, i ≤ j → j < v → capacity i ≤ capacity j)
    (hcount : ∀ i, i < v → k ≤ (own i).length)
    (hreject : ∀ i j, i < j → j < v → ∀ x ∈ own j, capacity i < load i + x) :
    (k : ℝ) / ((k : ℝ) + 1) * (∑ i ∈ Finset.range (v - 1), capacity i) ≤
      ∑ i ∈ Finset.range v, load i := by
  have blocks : ∀ a r, r ≤ k → a + r + 1 ≤ v →
      (∑ i ∈ Finset.range r, capacity (a + i)) ≤ ∑ i ∈ Finset.range (r + 1), load (a + i) := by
    intro a r hr hav
    have hp := firstFit_block_bound_unbounded
      (fun i : Fin r => capacity (a + i)) (fun i : Fin r => load (a + i))
      (fun j : Fin (own (a + r)).length => (own (a + r)).get j)
      (fun j => hsize (a + r) (by omega) _ (List.get_mem _ _))
      (by simpa using hr.trans (hcount (a + r) (by omega)))
      (fun i j => hreject (a + i) (a + r) (by omega) (by omega) _ (List.get_mem _ _))
    have hs : (∑ j : Fin (own (a + r)).length, (own (a + r)).get j) = (own (a + r)).sum := by
      rw [← List.sum_ofFn, List.ofFn_get]
    rw [hs] at hp
    have hw := hown (a + r) (by omega)
    rw [Finset.sum_range_succ]
    simpa only [Finset.sum_range] using hp.trans (add_le_add (le_refl _) hw)
  have hb := ordered_block_estimate k v capacity load hnonneg hmono blocks
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (show (0 : ℝ) < (k : ℝ) + 1 by positivity)).mpr
  nlinarith

end BinStretching
