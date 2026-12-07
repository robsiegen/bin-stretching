module

public import BinStretching.StartingPhysicalWeights
public import BinStretching.StartingLargeThreat

/-! # The residual weight budget comes from the actual physical prefix -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem Result.heavy_physical_large_weight {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (b : Fin m)
    (heavy : (result.final.tag b).heavyComplete = true) :
    4 ≤ ((result.final.physical b).map (largeWeight ε)).sum := by
  rw [result.physical_bin_weights hε _ (Or.inr rfl) b]
  apply result.large_weight_invariant hε b
  cases tag : result.final.tag b <;> simp_all [Tag.heavyComplete]

theorem Result.residual_large_weight {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Result m ε input) (hε : Admissible ε)
    (feasible : ListFeasible m (result.consumed ++ future)) :
    (∑ b, if (result.final.tag b).heavyComplete then 0 else
      ((result.final.physical b).map (largeWeight ε)).sum) +
      (future.map (largeWeight ε)).sum + 4 * count result.final.tag Tag.heavyComplete ≤ 4 * m := by
  have point (b : Fin m) :
      (if (result.final.tag b).heavyComplete then 0 else
        ((result.final.physical b).map (largeWeight ε)).sum) +
        4 * (if (result.final.tag b).heavyComplete then 1 else 0) ≤
        ((result.final.physical b).map (largeWeight ε)).sum := by
    by_cases heavy : (result.final.tag b).heavyComplete = true
    · simpa only [heavy, ite_true, mul_one, zero_add] using result.heavy_physical_large_weight hε b heavy
    · simp [heavy]
  have subtotal := Finset.sum_le_sum (s := Finset.univ) (fun b _ => point b)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at subtotal
  have physical : (∑ b, ((result.final.physical b).map (largeWeight ε)).sum) =
      (result.consumed.map (largeWeight ε)).sum := by
    calc
      _ = ∑ b, ((result.final.virtual b).map (largeWeight ε)).sum :=
        Finset.sum_congr rfl (fun b _ => result.physical_bin_weights hε _ (Or.inr rfl) b)
      _ = _ := result.virtual_weight _
  rw [physical] at subtotal
  have total := feasible.paper_weight_bound hε (largeWeight ε) (Or.inr (Or.inr rfl))
  simp only [List.map_append, List.sum_append] at total
  simp only [count] at *
  omega


end BinStretching.Starting
