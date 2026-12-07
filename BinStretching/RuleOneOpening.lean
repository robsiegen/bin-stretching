module

public import BinStretching.RuleOneTransport

/-! # Extending the physical binding when a method opens its next bin -/

@[expose] public section

namespace BinStretching.RuleOne

def appendAddress {m n : ℕ} (a : Fin n ↪ Fin m) (b : Fin m)
    (fresh : b ∉ Finset.univ.map a) : Fin (n + 1) ↪ Fin m :=
  ⟨Fin.snoc a b, Fin.snoc_injective_iff.mpr ⟨a.injective, by
    rintro ⟨i, hi⟩
    exact fresh (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)⟩⟩

@[simp] theorem appendAddress_last {m n : ℕ} (a : Fin n ↪ Fin m) (b : Fin m)
    (fresh : b ∉ Finset.univ.map a) : appendAddress a b fresh (Fin.last n) = b := by
  simp [appendAddress]

@[simp] theorem appendAddress_castSucc {m n : ℕ} (a : Fin n ↪ Fin m) (b : Fin m)
    (fresh : b ∉ Finset.univ.map a) (i : Fin n) : appendAddress a b fresh i.castSucc = a i := by
  simp [appendAddress]

theorem appendAddress_image {m n : ℕ} (a : Fin n ↪ Fin m) (b : Fin m)
    (fresh : b ∉ Finset.univ.map a) :
    Finset.univ.map (appendAddress a b fresh) = insert b (Finset.univ.map a) := by
  ext c
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Or.inl (appendAddress_last a b fresh)
    · exact Or.inr ⟨j, (appendAddress_castSucc a b fresh j).symm⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last n, by simp⟩
    · exact ⟨j.castSucc, appendAddress_castSucc a b fresh j⟩

def FFBinding.after_open {m n keep : ℕ} {capacity upper released : Fin n → ℝ}
    {s : OrderedFirstFit.State n} {run : OrderedFirstFit.Run keep capacity upper s}
    {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (binding : FFBinding run released ignored physical) (j : Fin n) (next : j.val = s.opened)
    (b : Fin m) (fresh : b ∉ binding.owned) (x : ℝ)
    (release : released j ≤ ignored b)
    (nextRun : OrderedFirstFit.Run keep capacity upper (OrderedFirstFit.put s j x (s.opened + 1))) :
    FFBinding nextRun released ignored (CreditedPacking.put physical b x) where
  address := appendAddress binding.address b fresh
  contents i := by
    change Fin (s.opened + 1) at i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have him : s.opened < n := by rw [← next]; exact j.isLt
      have hindex : (⟨s.opened, him⟩ : Fin n) = j := Fin.ext next.symm
      have hempty := run.shape.2.1 j (by omega)
      change (Function.update s.bins j (x :: s.bins j) ⟨s.opened, _⟩).Sublist
        (Function.update physical.bins b (x :: physical.bins b) (Fin.snoc (α := fun _ => Fin m) (fun k => binding.address k) b (Fin.last s.opened)))
      rw [Fin.snoc_last, Function.update_self, hindex, Function.update_self, hempty]
      exact (List.nil_sublist (physical.bins b)).cons_cons x
    · have hj : (⟨k.val, k.isLt.trans_le run.shape.1⟩ : Fin n) ≠ j := by
        intro he
        have hv := congrArg Fin.val he
        change k.val = j.val at hv
        have := k.isLt
        omega
      have hb : binding.address k ≠ b := by
        intro he
        exact fresh (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, he⟩)
      change (Function.update s.bins j (x :: s.bins j) ⟨k.val, _⟩).Sublist
        (Function.update physical.bins b (x :: physical.bins b) (Fin.snoc (α := fun _ => Fin m) (fun k => binding.address k) b k.castSucc))
      rw [Fin.snoc_castSucc, Function.update_of_ne hj, Function.update_of_ne hb]
      exact binding.contents k
  credit i := by
    change Fin (s.opened + 1) at i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have him : s.opened < n := by rw [← next]; exact j.isLt
      have hindex : (⟨s.opened, him⟩ : Fin n) = j := Fin.ext next.symm
      change released ⟨s.opened, _⟩ ≤ ignored (Fin.snoc (α := fun _ => Fin m) (fun k => binding.address k) b (Fin.last s.opened))
      rw [Fin.snoc_last, hindex]
      exact release
    · change released ⟨k.val, _⟩ ≤ ignored (Fin.snoc (α := fun _ => Fin m) (fun k => binding.address k) b k.castSucc)
      rw [Fin.snoc_castSucc]
      exact binding.credit k

end BinStretching.RuleOne
