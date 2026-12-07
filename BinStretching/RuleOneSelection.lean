module

public import BinStretching.RuleOneInitialization
public import BinStretching.FundedReserves

/-!
# Leftmost special selections preserve First Fit order

Promotion and removal steps cannot introduce an untouched bin to the left
of a previously selected leftmost special bin. The order used in the
capacity estimate is consequently compatible with interleaved packing
methods and the actual promotion policy.
-/

@[expose] public section

namespace BinStretching.BinPool

theorem Step.touched_mono {m : ℕ} {s t : State m} (h : Step s t) : s.touched ⊆ t.touched := by
  cases h with
  | touch => exact Finset.subset_insert _ _
  | removeSpecial => exact Finset.Subset.refl _
  | removeOutside => exact Finset.Subset.refl _
  | promote => exact Finset.Subset.refl _

theorem Steps.touched_mono {m : ℕ} {s t : State m} (h : Steps s t) : s.touched ⊆ t.touched := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | next previous step ih => exact ih.trans step.touched_mono

theorem Ordered.leftmost_special_le {m : ℕ} {s : State m} (ordered : Ordered s)
    (b : Fin m) (special : b ∈ s.special) (untouched : b ∉ s.touched)
    (first : ∀ i ∈ s.special, i ∉ s.touched → b ≤ i)
    (c : Fin m) (unused : c ∈ s.unused) (fresh : c ∉ s.touched) : b ≤ c := by
  by_cases h : b ≤ c
  · exact h
  · exact first c (ordered c unused fresh b special untouched (lt_of_not_ge h)) fresh

end BinStretching.BinPool

namespace BinStretching.RuleOne

end BinStretching.RuleOne

namespace BinStretching.PhysicalPool

end BinStretching.PhysicalPool
