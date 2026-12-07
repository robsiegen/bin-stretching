module

public import BinStretching.StageOneFunding

/-!
# Source credits release real ignored volume exactly once

Every eligible source contains at least one unit of ignored initial
volume. Spending it subtracts precisely one from its remaining ignored
account. The funding transitions are therefore genuine release steps in
the conserved ledger, including the final unsuccessful large-bin funding.
Combining these partial releases with the physical insertion run remains
a separate integration step.
-/

@[expose] public section

namespace BinStretching.StageOneFunding

open scoped BigOperators

noncomputable def remainingIgnored {m : ℕ} (ignored : Fin m → ℝ) (s : State m) (i : Fin m) : ℝ :=
  ignored i - if i ∈ s.spent then 1 else 0

noncomputable def ledger {m : ℕ} (ignored : Fin m → ℝ) (initialΦ : ℝ) (s : State m) : FillUpLedger :=
  ⟨initialΦ, ∑ i, remainingIgnored ignored s i, s.spent.card⟩

theorem remainingIgnored_sum {m : ℕ} (ignored : Fin m → ℝ) (s : State m) :
    (∑ i, remainingIgnored ignored s i) = (∑ i, ignored i) - (s.spent.card : ℝ) := by
  simp [remainingIgnored, Finset.sum_sub_distrib]

theorem Reachable.ignored_nonneg {m : ℕ} {sources : Finset (Fin m)} {s : State m}
    (h : Reachable sources s) (ignored : Fin m → ℝ) (hi : ∀ i, 0 ≤ ignored i)
    (unit : ∀ i ∈ sources, 1 ≤ ignored i) : ∀ i, 0 ≤ remainingIgnored ignored s i := by
  intro i
  by_cases hs : i ∈ s.spent
  · simp only [remainingIgnored, hs, ↓reduceIte]
    exact sub_nonneg.mpr (unit i (h.spent_subset hs))
  · simpa only [remainingIgnored, hs, ↓reduceIte, sub_zero] using hi i

theorem Step.spent_mono {m : ℕ} {s t : State m} (h : Step s t) : s.spent ⊆ t.spent := by
  cases h with
  | quarter => exact Finset.subset_insert _ _
  | large => exact Finset.subset_union_left
  | finish => exact Finset.subset_union_left

end BinStretching.StageOneFunding
