module

public import BinStretching.StartingPhysical
public import BinStretching.RuleOneItems

/-! # Item multiplicities under packing and virtual reassignment -/

@[expose] public section

namespace BinStretching.Starting

noncomputable def items {m : ℕ} (bins : Fin m → List ℝ) : List ℝ := Finset.univ.toList.flatMap bins

def ItemInvariant {m : ℕ} (xs : List ℝ) (s : State m) : Prop :=
  (items s.physical).Perm xs ∧ (items s.virtual).Perm xs

theorem initial_items (m : ℕ) : ItemInvariant [] (initial m) := by simp [ItemInvariant, items, initial]

theorem put_items {m : ℕ} {xs : List ℝ} {s : State m} (before : ItemInvariant xs s)
    (b : Fin m) (x : ℝ) (tag : Tag) : ItemInvariant (x :: xs) (put s b x tag) := by
  constructor
  · exact (RuleOne.flatMap_update_insert Finset.univ.toList s.physical b x (Finset.nodup_toList _) (by simp)).trans (before.1.cons x)
  · exact (RuleOne.flatMap_update_insert Finset.univ.toList s.virtual b x (Finset.nodup_toList _) (by simp)).trans (before.2.cons x)

theorem items_two_bins {m : ℕ} (old new : Fin m → List ℝ) (a b : Fin m) (distinct : a ≠ b)
    (outside : ∀ i, i ≠ a → i ≠ b → new i = old i)
    (pair : (new a ++ new b).Perm (old a ++ old b)) : (items new).Perm (items old) := by
  let order : List (Fin m) := Finset.univ.toList
  have nodup : order.Nodup := Finset.nodup_toList _
  have ma : a ∈ order := by simp [order]
  have mb : b ∈ order.erase a := (List.mem_erase_of_ne distinct.symm).mpr (by simp [order])
  have split := (List.perm_cons_erase ma).trans (List.Perm.cons a (List.perm_cons_erase mb))
  have rest : ((order.erase a).erase b).flatMap new = ((order.erase a).erase b).flatMap old := by
    apply List.flatMap_congr
    intro i member
    apply outside i
    · intro same
      subst i
      exact nodup.not_mem_erase (List.mem_of_mem_erase member)
    · intro same
      subst i
      exact (nodup.erase a).not_mem_erase member
  have first := List.Perm.flatMap_right new split
  have last := List.Perm.flatMap_right old split
  simp only [List.flatMap_cons] at first last
  rw [rest] at first
  have middle : (new a ++ (new b ++ ((order.erase a).erase b).flatMap old)).Perm
      (old a ++ (old b ++ ((order.erase a).erase b).flatMap old)) := by
    simpa only [List.append_assoc] using pair.append_right (((order.erase a).erase b).flatMap old)
  exact first.trans (middle.trans last.symm)

theorem items_sum {m : ℕ} (bins : Fin m → List ℝ) : (items bins).sum = ∑ b, (bins b).sum := by
  unfold items
  have flat (l : List (Fin m)) : (l.flatMap bins).sum = (l.map (fun b => (bins b).sum)).sum := by
    induction l with
    | nil => simp
    | cons b rest ih => simp [ih]
  rw [flat]
  exact Finset.sum_map_toList _ _


end BinStretching.Starting
