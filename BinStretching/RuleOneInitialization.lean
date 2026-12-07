module

public import BinStretching.FundedHistory

/-! # Constructing the initial method traces and their empty physical layout -/

@[expose] public section

namespace BinStretching.RuleOne

def FFMethod.initial {ε : ℝ} (kind : FFKind) (n : ℕ)
    (capacity upper released : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ capacity i) (hr : ∀ i, 0 ≤ released i)
    (conditions : FFConditions ε kind capacity upper released (OrderedFirstFit.initial n)) :
    FFMethod ε kind :=
  ⟨n, capacity, upper, released, OrderedFirstFit.initial n, OrderedFirstFit.Run.empty, hc, hr, conditions⟩

def HardMethod.initial {ε : ℝ} (kind : HardKind) (β : ℝ)
    (lower : (if kind = .quarterPlus then (9 - ε) / 2 else 4 - 4 * ε) ≤ β)
    (upper : β ≤ 6 - 6 * ε) : HardMethod ε kind :=
  ⟨β, lower, upper, [], ⟨⟨0, 0, .special⟩, [], 0⟩, QuotaGroups.Run.empty⟩

def emptyAddress {m n : ℕ} (h : n = 0) : Fin n ↪ Fin m where
  toFun i := False.elim (by have := i.isLt; omega)
  inj' i := False.elim (by have := i.isLt; omega)

@[simp] theorem emptyAddress_image {m n : ℕ} (h : n = 0) :
    Finset.univ.map (emptyAddress (m := m) h) = ∅ := by
  apply Finset.card_eq_zero.mp
  simp [h]

def Layout.empty {m : ℕ} {ε : ℝ} (ignored : Fin m → ℝ) (physical : CreditedPacking.State m)
    (methods : Methods ε) (ff : ∀ k, (methods.ff k).state.opened = 0)
    (hard : ∀ k, (methods.hard k).items = []) (removed : ∀ k, (methods.hard k).removed = 0)
    (immediate : methods.immediate = []) : Layout ε ignored physical where
  methods := methods
  ffBinding k :=
    { address := emptyAddress (ff k)
      contents i := False.elim (by have := i.isLt; have := ff k; omega)
      credit i := False.elim (by have := i.isLt; have := ff k; omega) }
  hardOwned := fun _ => ∅
  hardBinding k :=
    { own := fun _ => []
      contents := by simp
      inputs := by simp [hard k]
      used := by simp }
  hardClosed k := emptyAddress (removed k)
  hardClosed_owned k i := False.elim (by have := i.isLt; have := removed k; omega)
  immediateAddress := emptyAddress (by rw [immediate]; rfl)
  immediateBinding :=
    { own := fun _ => []
      contents := by simp
      inputs := by simp [immediate]
      used := by simp }

@[simp] theorem Layout.empty_owned {m : ℕ} {ε : ℝ} (ignored : Fin m → ℝ) (physical : CreditedPacking.State m)
    (methods : Methods ε) (ff : ∀ k, (methods.ff k).state.opened = 0)
    (hard : ∀ k, (methods.hard k).items = []) (removed : ∀ k, (methods.hard k).removed = 0)
    (immediate : methods.immediate = []) (k : Family) :
    (Layout.empty ignored physical methods ff hard removed immediate).owned k = ∅ := by
  rcases k with k | (k | k)
  · exact emptyAddress_image (ff k)
  · rfl
  · exact emptyAddress_image (by rw [immediate]; rfl)

namespace Controller

end Controller
end BinStretching.RuleOne
