module

public import BinStretching.RuleOneController

/-!
# Constructing updated physical layouts

Only the selected method changes its trace. All other bindings are
transported along the actual insertion, retaining their bin ownership.
-/

@[expose] public section

namespace BinStretching.RuleOne

def Layout.after_steps {m : ℕ} {ε : ℝ} {ignored initial capacity : Fin m → ℝ}
    {physical next : CreditedPacking.State m} (p : Layout ε ignored physical)
    (steps : CreditedPacking.Steps initial capacity physical next) : Layout ε ignored next where
  methods := p.methods
  ffBinding k := (p.ffBinding k).after_steps steps
  hardOwned := p.hardOwned
  hardBinding k := (p.hardBinding k).after_steps steps
  hardClosed := p.hardClosed
  hardClosed_owned := p.hardClosed_owned
  immediateAddress := p.immediateAddress
  immediateBinding := p.immediateBinding.after_steps steps

@[simp] theorem Layout.after_steps_owned {m : ℕ} {ε : ℝ} {ignored initial capacity : Fin m → ℝ}
    {physical next : CreditedPacking.State m} (p : Layout ε ignored physical)
    (steps : CreditedPacking.Steps initial capacity physical next) (k : Family) :
    (p.after_steps steps).owned k = p.owned k := by
  rcases k with k | (k | k) <;> rfl

@[simp] theorem Layout.after_steps_closed {m : ℕ} {ε : ℝ} {ignored initial capacity : Fin m → ℝ}
    {physical next : CreditedPacking.State m} (p : Layout ε ignored physical)
    (steps : CreditedPacking.Steps initial capacity physical next) (k : Family) :
    (p.after_steps steps).closed k = p.closed k := by
  rcases k with k | (k | k) <;> rfl

def Layout.withFF {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (p : Layout ε ignored physical) (kind : FFKind) (next : FFMethod ε kind)
    (binding : FFBinding next.run next.released ignored physical) : Layout ε ignored physical where
  methods := p.methods.withFF kind next
  ffBinding k := by
    cases kind <;> cases k <;> first | exact binding | exact p.ffBinding _
  hardOwned := p.hardOwned
  hardBinding := p.hardBinding
  hardClosed := p.hardClosed
  hardClosed_owned := p.hardClosed_owned
  immediateAddress := p.immediateAddress
  immediateBinding := p.immediateBinding

@[simp] theorem Layout.withFF_owned {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (p : Layout ε ignored physical) (kind : FFKind) (next : FFMethod ε kind)
    (binding : FFBinding next.run next.released ignored physical) (k : Family) :
    (p.withFF kind next binding).owned k = if k = .inl kind then binding.owned else p.owned k := by
  rcases k with k | (k | k)
  · cases kind <;> cases k <;> rfl
  · rfl
  · rfl

@[simp] theorem Layout.withFF_closed {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (p : Layout ε ignored physical) (kind : FFKind) (next : FFMethod ε kind)
    (binding : FFBinding next.run next.released ignored physical) (k : Family) :
    (p.withFF kind next binding).closed k =
      if k = .inl kind then Finset.univ.map binding.closureAddress else p.closed k := by
  rcases k with k | (k | k)
  · cases kind <;> cases k <;> rfl
  · rfl
  · rfl

def Layout.withHard {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (p : Layout ε ignored physical) (kind : HardKind) (next : HardMethod ε kind)
    (owned : Finset (Fin m)) (binding : ItemBinding next.items owned physical)
    (closed : Fin next.removed ↪ Fin m) (closed_owned : ∀ i, closed i ∈ owned) :
    Layout ε ignored physical where
  methods := p.methods.withHard kind next
  ffBinding := p.ffBinding
  hardOwned := Function.update p.hardOwned kind owned
  hardBinding k := by
    cases kind <;> cases k <;> first | exact binding | exact p.hardBinding _
  hardClosed k := by
    cases kind <;> cases k <;> first | exact closed | exact p.hardClosed _
  hardClosed_owned k := by
    cases kind <;> cases k <;> first | exact closed_owned | exact p.hardClosed_owned _
  immediateAddress := p.immediateAddress
  immediateBinding := p.immediateBinding

@[simp] theorem Layout.withHard_owned {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (p : Layout ε ignored physical) (kind : HardKind) (next : HardMethod ε kind)
    (owned : Finset (Fin m)) (binding : ItemBinding next.items owned physical)
    (closed : Fin next.removed ↪ Fin m) (closed_owned : ∀ i, closed i ∈ owned) (k : Family) :
    (p.withHard kind next owned binding closed closed_owned).owned k =
      if k = .inr (.inl kind) then owned else p.owned k := by
  rcases k with k | (k | k)
  · rfl
  · by_cases hk : k = kind
    · subst k
      simp [withHard, Layout.owned]
    · simp [withHard, Layout.owned, hk]
  · rfl

@[simp] theorem Layout.withHard_closed {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (p : Layout ε ignored physical) (kind : HardKind) (next : HardMethod ε kind)
    (owned : Finset (Fin m)) (binding : ItemBinding next.items owned physical)
    (closed : Fin next.removed ↪ Fin m) (closed_owned : ∀ i, closed i ∈ owned) (k : Family) :
    (p.withHard kind next owned binding closed closed_owned).closed k =
      if k = .inr (.inl kind) then Finset.univ.map closed else p.closed k := by
  rcases k with k | (k | k)
  · rfl
  · cases kind <;> cases k <;> rfl
  · rfl

end BinStretching.RuleOne
