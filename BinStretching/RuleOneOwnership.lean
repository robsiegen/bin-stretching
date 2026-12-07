module

public import BinStretching.RuleOneLayouts
public import BinStretching.RuleOneSelection

/-! # Untouched bins are fresh for every packing method -/

@[expose] public section

namespace BinStretching.RuleOne

theorem Layout.owned_nonempty {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {physical : CreditedPacking.State m} (layout : Layout ε ignored physical)
    (kind : Family) (i : Fin m) (owned : i ∈ layout.owned kind) : physical.bins i ≠ [] := by
  rcases kind with kind | (kind | kind)
  · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp owned
    exact (layout.ffBinding kind).nonempty (layout.methods.ff kind).capacity_nonneg j
  · exact (layout.hardBinding kind).nonempty i owned
  · exact layout.immediateBinding.nonempty i owned

namespace Controller

theorem State.fresh_of_untouched {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (s : State m ε ignored) (tracked : PhysicalPool.Touched s.base.physical)
    (i : Fin m) (untouched : i ∉ s.base.physical.pool.touched) :
    ∀ kind, i ∉ s.layout.owned kind := by
  intro kind owned
  exact untouched ((tracked i).mpr (s.layout.owned_nonempty kind i owned))

theorem Run.fresh_of_untouched {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (i : Fin m) (untouched : i ∉ s.base.physical.pool.touched) :
    ∀ kind, i ∉ s.layout.owned kind :=
  s.fresh_of_untouched h.components.1.physical.components.2.2 i untouched


end Controller
end BinStretching.RuleOne
