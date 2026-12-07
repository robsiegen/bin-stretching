module

public import BinStretching.StartingComplete

/-! # Reindexing finite physical bins in decreasing accounting order -/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

def loadOrder {m : ℕ} (load : Fin m → ℝ) (a b : Fin m) : Prop :=
  load b < load a ∨ load a = load b ∧ a ≤ b

instance loadOrder_refl {m : ℕ} (load : Fin m → ℝ) : Std.Refl (loadOrder load) where
  refl _a := Or.inr ⟨rfl, le_rfl⟩

instance loadOrder_trans {m : ℕ} (load : Fin m → ℝ) : IsTrans (Fin m) (loadOrder load) where
  trans a b c first second := by
    rcases first with first | ⟨eq1, first⟩
    · rcases second with second | ⟨eq2, _⟩
      · exact Or.inl (lt_trans second first)
      · exact Or.inl (by linarith)
    · rcases second with second | ⟨eq2, second⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨eq1.trans eq2, first.trans second⟩

instance loadOrder_antisymm {m : ℕ} (load : Fin m → ℝ) : Std.Antisymm (loadOrder load) where
  antisymm a b first second := by
    rcases first with first | ⟨eq1, first⟩
    · rcases second with second | ⟨eq2, _⟩ <;> linarith
    · rcases second with second | ⟨_, second⟩
      · linarith
      · exact le_antisymm first second

instance loadOrder_total {m : ℕ} (load : Fin m → ℝ) : Std.Total (loadOrder load) where
  total a b := by
    rcases lt_trichotomy (load a) (load b) with less | same | greater
    · exact Or.inr (Or.inl less)
    · rcases le_total a b with order | order
      · exact Or.inl (Or.inr ⟨same, order⟩)
      · exact Or.inr (Or.inr ⟨same.symm, order⟩)
    · exact Or.inl (Or.inl greater)

noncomputable def sortedBins {m : ℕ} (load : Fin m → ℝ) : List (Fin m) :=
  Finset.univ.toList.mergeSort (fun a b => decide (loadOrder load a b))

theorem sortedBins_perm {m : ℕ} (load : Fin m → ℝ) : (sortedBins load).Perm Finset.univ.toList :=
  List.mergeSort_perm _ _

theorem sortedBins_length {m : ℕ} (load : Fin m → ℝ) : (sortedBins load).length = m := by
  rw [(sortedBins_perm load).length_eq]
  simp

theorem sortedBins_nodup {m : ℕ} (load : Fin m → ℝ) : (sortedBins load).Nodup :=
  (sortedBins_perm load).nodup_iff.mpr (Finset.nodup_toList _)

theorem sortedBins_mem {m : ℕ} (load : Fin m → ℝ) (b : Fin m) : b ∈ sortedBins load :=
  (sortedBins_perm load).mem_iff.mpr (by simp)

theorem sortedBins_ordered {m : ℕ} (load : Fin m → ℝ) : (sortedBins load).Pairwise (loadOrder load) := by
  have sorted := List.pairwise_mergeSort (le := fun a b => decide (loadOrder load a b))
    (by intro a b c; simp only [decide_eq_true_eq]; exact (loadOrder_trans load).trans a b c)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact (loadOrder_total load).total a b)
    (Finset.univ.toList : List (Fin m))
  simpa only [sortedBins, decide_eq_true_eq] using sorted

noncomputable def sortedEquiv {m : ℕ} (load : Fin m → ℝ) : Fin m ≃ Fin m where
  toFun i := (sortedBins load).get ((finCongr (sortedBins_length load)).symm i)
  invFun a := ⟨(sortedBins load).idxOf a, by
    exact lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (sortedBins_mem load a)) (sortedBins_length load)⟩
  left_inv i := by
    apply Fin.ext
    change (sortedBins load).idxOf ((sortedBins load).get _) = i.val
    rw [List.get_idxOf (sortedBins_nodup load)]
    rfl
  right_inv a := by
    change (sortedBins load).get ⟨(sortedBins load).idxOf a, _⟩ = a
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (sortedBins_mem load a))

theorem sortedEquiv_decreasing {m : ℕ} (load : Fin m → ℝ) (a b : Fin m) (order : a ≤ b) :
    load (sortedEquiv load b) ≤ load (sortedEquiv load a) := by
  have related := (sortedBins_ordered load).rel_get_of_le (a := (finCongr (sortedBins_length load)).symm a)
    (b := (finCongr (sortedBins_length load)).symm b) order
  change loadOrder load (sortedEquiv load a) (sortedEquiv load b) at related
  rcases related with less | ⟨same, _⟩
  · exact less.le
  · exact same.symm.le

end BinStretching.Starting
