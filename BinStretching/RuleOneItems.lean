module

public import BinStretching.RuleOneTransport

/-! # Multiplicity-preserving physical bindings for quota and immediate items -/

@[expose] public section

namespace BinStretching.RuleOne

theorem flatMap_update_notMem {α β : Type*} [DecidableEq α] (l : List α)
    (f : α → List β) (j : α) (ys : List β) (hj : j ∉ l) :
    l.flatMap (Function.update f j ys) = l.flatMap f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ≠ j := by intro he; subst a; exact hj (by simp)
    have hl : j ∉ l := fun h => hj (List.mem_cons_of_mem _ h)
    simp only [List.flatMap_cons, Function.update_of_ne ha, ih hl]

theorem flatMap_update_insert {α β : Type*} [DecidableEq α] (l : List α)
    (f : α → List β) (j : α) (x : β) (hd : l.Nodup) (hj : j ∈ l) :
    (l.flatMap (Function.update f j (x :: f j))).Perm (x :: l.flatMap f) := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    have hn := List.nodup_cons.mp hd
    by_cases he : a = j
    · subst a
      rw [List.flatMap_cons, Function.update_self, flatMap_update_notMem l f j _ hn.1]
      simp
    · have hmem : j ∈ l := (List.mem_cons.mp hj).resolve_left (Ne.symm he)
      rw [List.flatMap_cons, Function.update_of_ne he, List.flatMap_cons]
      exact ((ih hn.2 hmem).append_left (f a)).trans List.perm_middle

def ItemBinding.after_insert {m : ℕ} {items : List ℝ} {owned : Finset (Fin m)}
    {physical : CreditedPacking.State m} (binding : ItemBinding items owned physical)
    (j : Fin m) (hj : j ∈ owned) (x : ℝ) :
    ItemBinding (x :: items) owned (CreditedPacking.put physical j x) where
  own := Function.update binding.own j (x :: binding.own j)
  contents i hi := by
    by_cases he : i = j
    · subst i
      simpa only [CreditedPacking.put, Function.update_self] using (binding.contents j hj).cons_cons x
    · simpa only [CreditedPacking.put, Function.update_of_ne he] using binding.contents i hi
  inputs := (binding.inputs.cons x).trans
    (flatMap_update_insert owned.toList binding.own j x (Finset.nodup_toList _)
      (Finset.mem_toList.mpr hj)).symm
  used i hi := by
    by_cases he : i = j
    · subst i; simp
    · simpa only [Function.update_of_ne he] using binding.used i hi

def ItemBinding.after_open {m : ℕ} {items : List ℝ} {owned : Finset (Fin m)}
    {physical : CreditedPacking.State m} (binding : ItemBinding items owned physical)
    (j : Fin m) (hj : j ∉ owned) (x : ℝ) :
    ItemBinding (x :: items) (insert j owned) (CreditedPacking.put physical j x) where
  own := Function.update binding.own j [x]
  contents i hi := by
    by_cases he : i = j
    · subst i
      simpa only [CreditedPacking.put, Function.update_self] using
        (List.nil_sublist (physical.bins j)).cons_cons x
    · have hm := (Finset.mem_insert.mp hi).resolve_left he
      simpa only [CreditedPacking.put, Function.update_of_ne he] using binding.contents i hm
  inputs := by
    have hp := List.Perm.flatMap_right (Function.update binding.own j [x]) (Finset.toList_insert hj)
    have hnot : j ∉ owned.toList := by simpa using hj
    rw [List.flatMap_cons, Function.update_self, flatMap_update_notMem owned.toList binding.own j [x] hnot] at hp
    simpa using (binding.inputs.cons x).trans hp.symm
  used i hi := by
    by_cases he : i = j
    · subst i; simp
    · simpa only [Function.update_of_ne he] using binding.used i ((Finset.mem_insert.mp hi).resolve_left he)

end BinStretching.RuleOne
