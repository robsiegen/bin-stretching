module

public import BinStretching.StartingLargeInvariant
public import BinStretching.MaximumThreat

/-! # Offline feasibility of the actually consumed starting-phase prefix -/

@[expose] public section

namespace BinStretching

open scoped BigOperators

theorem Feasible.comap_injective {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ} {sizes : ι → ℝ}
    (feasible : Feasible m sizes) (f : κ → ι) (injective : Function.Injective f) :
    Feasible m (fun j => sizes (f j)) := by
  classical
  obtain ⟨positive, assignment, capacity⟩ := feasible
  refine ⟨fun j => positive (f j), (fun j => assignment (f j)), fun b => ?_⟩
  have smaller : binSum (fun j => assignment (f j)) (fun j => sizes (f j)) b =
      ∑ i ∈ Finset.univ.image f, if assignment i = b then sizes i else 0 := by
    rw [Finset.sum_image (fun j _ k _ same => injective same)]
    rfl
  rw [smaller]
  apply le_trans ?_ (capacity b)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
    intro i _ _; split_ifs; exact (positive i).le; rfl)

theorem ListFeasible.prefix {m : ℕ} {front rest : List ℝ} (feasible : ListFeasible m (front ++ rest)) :
    ListFeasible m front := by
  let embed : Fin front.length → Fin (front ++ rest).length := fun i => ⟨i.val, by simp only [List.length_append]; omega⟩
  have injective : Function.Injective embed := by
    intro i j same
    apply Fin.ext
    exact congrArg (fun k : Fin (front ++ rest).length => k.val) same
  have pulled := feasible.comap_injective embed injective
  have sizes : (fun i : Fin front.length => (front ++ rest).get (embed i)) = fun i => front.get i := by
    funext i
    change (front ++ rest)[i.val] = front[i.val]
    exact List.getElem_append_left i.isLt
  change Feasible m (fun i : Fin front.length => front.get i)
  rw [sizes] at pulled
  exact pulled

namespace Starting

theorem Result.consumed_feasible {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (feasible : ListFeasible m input) : ListFeasible m result.consumed := by
  rw [result.inputSplit] at feasible
  exact feasible.prefix

end Starting
end BinStretching
