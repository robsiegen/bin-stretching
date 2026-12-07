module

public import BinStretching.PackingIntervals
public import BinStretching.StageOneCredit

/-!
# Physical first-use releases and independent Stage-1 funding

Only the designated first-use account is released by an insertion.
The source account changes only when a StageOneFunding step spends a
source. In particular, inserting into an initial source bin cannot spend
or refund its funding credit. These operations may be interleaved freely.
-/

@[expose] public section

namespace BinStretching.CombinedCredit

open scoped BigOperators

structure State (m : ℕ) where
  packing : CreditedPacking.State m
  funding : StageOneFunding.State m

noncomputable def volume {m : ℕ} (s : State m) : ℝ :=
  s.packing.V + (s.funding.spent.card : ℝ)

noncomputable def remainingIgnored {m : ℕ} (fundingIgnored : Fin m → ℝ)
    (s : State m) (i : Fin m) : ℝ :=
  s.packing.ignored i + StageOneFunding.remainingIgnored fundingIgnored s.funding i

inductive Run {m : ℕ} (initial capacity firstIgnored : Fin m → ℝ)
    (initialΦ : ℝ) (sources : Finset (Fin m)) : List ℝ → State m → Prop
  | initial : Run initial capacity firstIgnored initialΦ sources []
      ⟨⟨fun _ => [], firstIgnored, initialΦ, 0⟩, StageOneFunding.initial sources⟩
  | pack {xs s} (previous : Run initial capacity firstIgnored initialΦ sources xs s)
      (i : Fin m) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ s.packing.Φ)
      (fits : initial i + (s.packing.bins i).sum + x ≤ capacity i) :
      Run initial capacity firstIgnored initialΦ sources (x :: xs)
        ⟨CreditedPacking.put s.packing i x, s.funding⟩
  | fund {xs s} (previous : Run initial capacity firstIgnored initialΦ sources xs s)
      (next : StageOneFunding.State m) (step : StageOneFunding.Step s.funding next) :
      Run initial capacity firstIgnored initialΦ sources xs ⟨s.packing, next⟩

theorem Run.components {m : ℕ} {initial capacity firstIgnored : Fin m → ℝ}
    {initialΦ : ℝ} {sources : Finset (Fin m)} {xs : List ℝ} {s : State m}
    (h : Run initial capacity firstIgnored initialΦ sources xs s) :
    CreditedPacking.Run initial capacity firstIgnored initialΦ xs s.packing ∧
      StageOneFunding.Reachable sources s.funding := by
  induction h with
  | initial => exact ⟨CreditedPacking.Run.empty, StageOneFunding.Reachable.initial⟩
  | pack previous i x hx hw hf ih =>
    exact ⟨CreditedPacking.Run.pack ih.1 i x hx hw hf, ih.2⟩
  | fund previous next step ih => exact ⟨ih.1, StageOneFunding.Reachable.step ih.2 step⟩

theorem Run.credit_identity {m : ℕ} {initial capacity firstIgnored : Fin m → ℝ}
    {initialΦ : ℝ} {sources : Finset (Fin m)} {xs : List ℝ} {s : State m}
    (h : Run initial capacity firstIgnored initialΦ sources xs s)
    (hi : ∀ i, 0 ≤ firstIgnored i) :
    volume s = xs.sum + (∑ i, firstIgnored i) - (∑ i, s.packing.ignored i) +
      (s.funding.spent.card : ℝ) := by
  rw [volume, h.components.1.credited_volume hi]

theorem Run.balance {m : ℕ} {initial capacity firstIgnored : Fin m → ℝ}
    {initialΦ : ℝ} {sources : Finset (Fin m)} {xs : List ℝ} {s : State m}
    (h : Run initial capacity firstIgnored initialΦ sources xs s)
    (hi : ∀ i, 0 ≤ firstIgnored i) (fundingIgnored : Fin m → ℝ) :
    s.packing.Φ + (∑ i, remainingIgnored fundingIgnored s i) + volume s =
      initialΦ + ∑ i, (firstIgnored i + fundingIgnored i) := by
  rw [h.components.1.remaining_volume, h.credit_identity hi]
  simp only [remainingIgnored, Finset.sum_add_distrib, StageOneFunding.remainingIgnored_sum]
  ring

theorem Run.remaining_nonneg {m : ℕ} {initial capacity firstIgnored : Fin m → ℝ}
    {initialΦ : ℝ} {sources : Finset (Fin m)} {xs : List ℝ} {s : State m}
    (h : Run initial capacity firstIgnored initialΦ sources xs s)
    (hi : ∀ i, 0 ≤ firstIgnored i) (fundingIgnored : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ fundingIgnored i) (unit : ∀ i ∈ sources, 1 ≤ fundingIgnored i) :
    ∀ i, 0 ≤ remainingIgnored fundingIgnored s i := by
  intro i
  exact add_nonneg (h.components.1.ignored_nonneg hi i)
    (h.components.2.ignored_nonneg fundingIgnored hf unit i)

/-- The two release mechanisms cannot credit more than the real initial
ignored allocation, even if a source bin receives new input items. -/
theorem Run.no_double_credit {m : ℕ} {initial capacity firstIgnored : Fin m → ℝ}
    {initialΦ : ℝ} {sources : Finset (Fin m)} {xs : List ℝ} {s : State m}
    (h : Run initial capacity firstIgnored initialΦ sources xs s)
    (hi : ∀ i, 0 ≤ firstIgnored i) (fundingIgnored actualIgnored : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ fundingIgnored i) (unit : ∀ i ∈ sources, 1 ≤ fundingIgnored i)
    (allocation : ∀ i, firstIgnored i + fundingIgnored i ≤ actualIgnored i) :
    volume s ≤ xs.sum + ∑ i, actualIgnored i := by
  have balance := h.balance hi fundingIgnored
  have remaining := Finset.sum_nonneg
    (fun i (_ : i ∈ Finset.univ) => h.remaining_nonneg hi fundingIgnored hf unit i)
  have allocationSum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => allocation i)
  rw [h.components.1.remaining_volume] at balance
  linarith

end BinStretching.CombinedCredit
