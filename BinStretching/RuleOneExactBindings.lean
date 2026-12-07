module

public import BinStretching.RuleOneOwnership

/-!
# Exact live First Fit bindings

Volume lower bounds need only sublists. Translating an actual physical
First Fit rejection also needs equality of the live lists and the actual
free capacities. These stronger bindings are constructed by the same
insert/open operations and survive unrelated insertions. Retired methods
may continue to use the weaker sublist binding.
-/

@[expose] public section

namespace BinStretching.RuleOne

section

variable {m n keep : ℕ} {capacity upper released : Fin n → ℝ}
  {s : OrderedFirstFit.State n} {run : OrderedFirstFit.Run keep capacity upper s}
  {ignored initial physicalCapacity : Fin m → ℝ} {physical : CreditedPacking.State m}

def FFBinding.Exact (binding : FFBinding run released ignored physical)
    (initial physicalCapacity : Fin m → ℝ) : Prop :=
  (∀ i, physical.bins (binding.address i) = s.bins ⟨i.val, i.isLt.trans_le run.shape.1⟩) ∧
    (∀ i, physicalCapacity (binding.address i) - initial (binding.address i) =
      capacity ⟨i.val, i.isLt.trans_le run.shape.1⟩)

theorem FFBinding.Exact.fits {binding : FFBinding run released ignored physical}
    (exact : binding.Exact initial physicalCapacity) (i : Fin s.opened) (x : ℝ) :
    (s.bins ⟨i.val, i.isLt.trans_le run.shape.1⟩).sum + x ≤
        capacity ⟨i.val, i.isLt.trans_le run.shape.1⟩ ↔
      initial (binding.address i) + (physical.bins (binding.address i)).sum + x ≤
        physicalCapacity (binding.address i) := by
  rw [exact.1 i]
  have hc := exact.2 i
  constructor <;> intro h <;> linarith

theorem FFBinding.Exact.rejects {binding : FFBinding run released ignored physical}
    (exact : binding.Exact initial physicalCapacity) (i : Fin s.opened) (x : ℝ) :
    capacity ⟨i.val, i.isLt.trans_le run.shape.1⟩ <
        (s.bins ⟨i.val, i.isLt.trans_le run.shape.1⟩).sum + x ↔
      physicalCapacity (binding.address i) <
        initial (binding.address i) + (physical.bins (binding.address i)).sum + x := by
  rw [exact.1 i]
  have hc := exact.2 i
  constructor <;> intro h <;> linarith

theorem FFBinding.exact_empty (binding : FFBinding run released ignored physical)
    (empty : s.opened = 0) : binding.Exact initial physicalCapacity := by
  constructor <;> intro i <;> exact False.elim (by have := i.isLt; omega)

theorem FFBinding.Exact.after_insert {binding : FFBinding run released ignored physical}
    (exact : binding.Exact initial physicalCapacity) (j : Fin n) (opened : j.val < s.opened) (x : ℝ)
    (own : Fin n → List ℝ)
    (nextRun : OrderedFirstFit.Run keep capacity upper
      ⟨s.opened, Function.update s.bins j (x :: s.bins j), own⟩) :
    (binding.after_insert j opened x own nextRun).Exact initial physicalCapacity := by
  refine ⟨?_, exact.2⟩
  intro i
  by_cases he : i.val = j.val
  · have address : i = ⟨j.val, opened⟩ := Fin.ext he
    change (CreditedPacking.put physical (binding.address ⟨j.val, opened⟩) x).bins (binding.address i) =
      Function.update s.bins j (x :: s.bins j) ⟨i.val, _⟩
    simp only [CreditedPacking.put, address, Function.update_self]
    congr 1
    exact exact.1 ⟨j.val, opened⟩
  · have index : (⟨i.val, i.isLt.trans_le run.shape.1⟩ : Fin n) ≠ j := fun h => he (congrArg Fin.val h)
    have address : binding.address i ≠ binding.address ⟨j.val, opened⟩ := by
      intro h
      exact he (congrArg Fin.val (binding.address.injective h))
    simpa only [FFBinding.after_insert, CreditedPacking.put, Function.update_of_ne address,
      Function.update_of_ne index] using exact.1 i

theorem FFBinding.Exact.after_unrelated {binding : FFBinding run released ignored physical}
    (exact : binding.Exact initial physicalCapacity) (b : Fin m) (x : ℝ)
    (fresh : b ∉ binding.owned) (nonneg : 0 ≤ x) (within : x ≤ physical.Φ)
    (fits : initial b + (physical.bins b).sum + x ≤ physicalCapacity b) :
    (binding.after_steps (CreditedPacking.Steps.pack (CreditedPacking.Steps.refl _) b x nonneg within fits)).Exact
      initial physicalCapacity := by
  refine ⟨?_, exact.2⟩
  intro i
  have ne : binding.address i ≠ b := by
    intro he
    exact fresh (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, he⟩)
  simpa only [FFBinding.after_steps, CreditedPacking.put, Function.update_of_ne ne] using exact.1 i

theorem FFBinding.Exact.after_open {binding : FFBinding run released ignored physical}
    (exact : binding.Exact initial physicalCapacity) (j : Fin n) (next : j.val = s.opened)
    (b : Fin m) (fresh : b ∉ binding.owned) (x : ℝ) (release : released j ≤ ignored b)
    (empty : physical.bins b = []) (bound : physicalCapacity b - initial b = capacity j)
    (nextRun : OrderedFirstFit.Run keep capacity upper (OrderedFirstFit.put s j x (s.opened + 1))) :
    (binding.after_open j next b fresh x release nextRun).Exact initial physicalCapacity := by
  constructor
  · intro i
    change Fin (s.opened + 1) at i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have him : s.opened < n := by rw [← next]; exact j.isLt
      have index : (⟨s.opened, him⟩ : Fin n) = j := Fin.ext next.symm
      have localEmpty := run.shape.2.1 j (by omega)
      change (CreditedPacking.put physical b x).bins (appendAddress binding.address b fresh (Fin.last s.opened)) =
        Function.update s.bins j (x :: s.bins j) ⟨s.opened, _⟩
      simp [appendAddress, CreditedPacking.put, index, empty, localEmpty]
    · have index : (⟨k.val, k.isLt.trans_le run.shape.1⟩ : Fin n) ≠ j := by
        intro he
        have hv : k.val = j.val := congrArg Fin.val he
        have := k.isLt
        omega
      have address : binding.address k ≠ b := by
        intro he
        exact fresh (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, he⟩)
      change (CreditedPacking.put physical b x).bins (appendAddress binding.address b fresh k.castSucc) =
        Function.update s.bins j (x :: s.bins j) ⟨k.val, _⟩
      simpa [appendAddress, CreditedPacking.put, address, index] using exact.1 k
  · intro i
    change Fin (s.opened + 1) at i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have him : s.opened < n := by rw [← next]; exact j.isLt
      have index : (⟨s.opened, him⟩ : Fin n) = j := Fin.ext next.symm
      change physicalCapacity (appendAddress binding.address b fresh (Fin.last s.opened)) -
        initial (appendAddress binding.address b fresh (Fin.last s.opened)) = capacity ⟨s.opened, _⟩
      simpa [appendAddress, index] using bound
    · change physicalCapacity (appendAddress binding.address b fresh k.castSucc) -
        initial (appendAddress binding.address b fresh k.castSucc) = capacity ⟨k.val, _⟩
      simpa [appendAddress] using exact.2 k

end
end BinStretching.RuleOne
