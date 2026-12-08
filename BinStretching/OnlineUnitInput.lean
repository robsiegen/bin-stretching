module

public import BinStretching.OnlineNormalization

/-! # Unit-capacity feasibility matches the paper's item and prefix model -/

@[expose] public section

namespace BinStretching.OnlinePacking

open scoped BigOperators

theorem UnitFeasible.item_bounds {m : ℕ} {xs : List ℝ} (feasible : UnitFeasible m xs)
    (x : ℝ) (member : x ∈ xs) : 0 < x ∧ x ≤ 1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
  refine ⟨feasible.1 i, ?_⟩
  have size := feasible.scaled.item_bounds (12 * xs.get i) (List.mem_map_of_mem (List.get_mem _ _))
  linarith

theorem UnitFeasible.prefix {m : ℕ} {front rest : List ℝ}
    (feasible : UnitFeasible m (front ++ rest)) : UnitFeasible m front := by
  classical
  let embed : Fin front.length → Fin (front ++ rest).length :=
    fun i => ⟨i.val, by simp only [List.length_append]; omega⟩
  have injective : Function.Injective embed := by
    intro i j same
    apply Fin.ext
    exact congrArg (fun k : Fin (front ++ rest).length => k.val) same
  obtain ⟨positive, assignment, capacity⟩ := feasible
  have sizes : ∀ i : Fin front.length, (front ++ rest).get (embed i) = front.get i :=
    fun i => List.getElem_append_left i.isLt
  refine ⟨fun i => (sizes i) ▸ positive (embed i), (fun i => assignment (embed i)), fun b => ?_⟩
  have smaller : binSum (fun i => assignment (embed i)) front.get b =
      ∑ i ∈ Finset.univ.image embed, if assignment i = b then (front ++ rest).get i else 0 := by
    rw [Finset.sum_image (fun i _ j _ same => injective same)]
    simp only [binSum, sizes]
  rw [smaller]
  apply le_trans ?_ (capacity b)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
    intro i _ _; split_ifs; exact (positive i).le; rfl)

theorem Strategy.UnitCorrect.prefix_bound {m : ℕ} {ratio : ℝ} {strategy : Strategy m}
    (correct : strategy.UnitCorrect ratio) {front rest : List ℝ}
    (feasible : UnitFeasible m (front ++ rest)) (b : Fin m) :
    strategy.prefixLoad front b ≤ ratio := by
  rw [Strategy.prefixLoad_eq_assignment]
  exact correct front feasible.prefix b


end BinStretching.OnlinePacking
