module

public import BinStretching.FillUpOwnershipCounts
public import BinStretching.StartingResidualWeight

/-! # Method weights are charged to disjoint actual physical item lists -/

@[expose] public section

namespace BinStretching.CreditedPacking

open scoped BigOperators

theorem Run.weight_sum {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (run : Run initial capacity ignored initialΦ xs s) (w : ℝ → ℕ) :
    (∑ b, ((s.bins b).map w).sum) = (xs.map w).sum := by
  classical
  induction run with
  | empty => simp
  | @pack xs s previous b x nonneg within fits ih =>
    have point (i : Fin m) : (((put s b x).bins i).map w).sum =
        ((s.bins i).map w).sum + if i = b then w x else 0 := by
      by_cases same : i = b
      · subst i; simp [put, Nat.add_comm]
      · simp [put, same]
    simp only [point, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ih, List.map_cons, List.sum_cons, Nat.add_comm]

end BinStretching.CreditedPacking

namespace BinStretching.RuleOne

open scoped BigOperators

theorem ItemBinding.weight_le {m : ℕ} {items : List ℝ} {owned : Finset (Fin m)}
    {physical : CreditedPacking.State m} (binding : ItemBinding items owned physical) (w : ℝ → ℕ) :
    (items.map w).sum ≤ ∑ i ∈ owned, ((physical.bins i).map w).sum := by
  have flat (l : List (Fin m)) : ((l.flatMap binding.own).map w).sum =
      (l.map (fun i => ((binding.own i).map w).sum)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  rw [(binding.inputs.map w).sum_eq, flat]
  have total : (owned.toList.map (fun i => ((binding.own i).map w).sum)).sum =
      ∑ i ∈ owned, ((binding.own i).map w).sum := by simp
  rw [total]
  exact Finset.sum_le_sum (fun i member => ((binding.contents i member).map w).sum_le_sum (by simp))

noncomputable def FFMethod.itemWeight {ε : ℝ} {kind : FFKind} (a : FFMethod ε kind) (w : ℝ → ℕ) : ℕ :=
  ∑ i : Fin a.state.opened, ((a.state.own ⟨i.val, i.isLt.trans_le a.run.shape.1⟩).map w).sum

theorem FFBinding.weight_le {m : ℕ} {ε : ℝ} {kind : FFKind} {a : FFMethod ε kind}
    {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (binding : FFBinding a.run a.released ignored physical) (w : ℝ → ℕ) :
    a.itemWeight w ≤ ∑ i ∈ binding.owned, ((physical.bins i).map w).sum := by
  unfold FFMethod.itemWeight FFBinding.owned
  rw [Finset.sum_map]
  apply Finset.sum_le_sum
  intro i _
  have own := (a.run.mixed.invariants a.capacity_nonneg).2.2.1 ⟨i.val, i.isLt.trans_le a.run.shape.1⟩
  exact ((own.trans (binding.contents i)).map w).sum_le_sum (by simp)

noncomputable def Methods.itemWeight {ε : ℝ} (a : Methods ε) (w : ℝ → ℕ) : Family → ℕ
  | .inl k => (a.ff k).itemWeight w
  | .inr (.inl k) => ((a.hard k).items.map w).sum
  | .inr (.inr _) => (a.immediate.map w).sum

theorem Layout.itemWeight_le {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (layout : Layout ε ignored physical) (w : ℝ → ℕ)
    (separate : Pairwise (fun i j => Disjoint (layout.owned i) (layout.owned j))) :
    (∑ k, layout.methods.itemWeight w k) ≤ ∑ b, ((physical.bins b).map w).sum := by
  classical
  have localBound (k : Family) : layout.methods.itemWeight w k ≤
      ∑ b ∈ layout.owned k, ((physical.bins b).map w).sum := by
    rcases k with k | (k | k)
    · exact (layout.ffBinding k).weight_le w
    · exact (layout.hardBinding k).weight_le w
    · exact layout.immediateBinding.weight_le w
  have total := Finset.sum_le_sum (s := Finset.univ) (fun k _ => localBound k)
  rw [← Finset.sum_biUnion (fun i _ j _ different => separate different)] at total
  exact total.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

namespace Controller

theorem MethodRun.item_weight_budget {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (run : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε)
    (w : ℝ → ℕ) : (∑ k, s.layout.methods.itemWeight w k) ≤ (xs.map w).sum := by
  have certified := (run.invariants hε).1.invariants.1
  have bound := s.layout.itemWeight_le w certified.valid.1
  have physical := certified.components.1.physical.components.1
  exact bound.trans_eq (physical.weight_sum w)

end Controller
end BinStretching.RuleOne
