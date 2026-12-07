module

public import BinStretching.StartingTypes
public import BinStretching.QuarterBalance

/-! # Concrete finite sets and counts of starting-phase bins -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

abbrev Partition (m : ℕ) := Fin m → Tag

def selected {m : ℕ} (s : Partition m) (p : Tag → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun b => p (s b)

def count {m : ℕ} (s : Partition m) (p : Tag → Bool) : ℕ :=
  ∑ b, if p (s b) then 1 else 0

def tagCount {m : ℕ} (s : Partition m) (tag : Tag) : ℕ := count s (· == tag)

def quarterCounts {m : ℕ} (s : Partition m) : QuarterCounts :=
  ⟨count s Tag.q1, count s Tag.q2, tagCount s .halfQuarter⟩

theorem selected_card {m : ℕ} (s : Partition m) (p : Tag → Bool) :
    (selected s p).card = count s p := by simp only [selected, count, Finset.card_filter]

theorem count_update {m : ℕ} (s : Partition m) (p : Tag → Bool) (b : Fin m) (tag : Tag) :
    count (Function.update s b tag) p + (if p (s b) then 1 else 0) =
      count s p + (if p tag then 1 else 0) := by
  have pointwise : ∀ i : Fin m,
      (if p (Function.update s b tag i) then 1 else 0) + (if i = b then (if p (s b) then 1 else 0) else 0) =
      (if p (s i) then 1 else 0) + (if i = b then (if p tag then 1 else 0) else 0) := by
    intro i
    by_cases same : i = b
    · subst i; simp [Nat.add_comm]
    · simp [same]
  have sums := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => pointwise i)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, count] using sums

theorem count_positive {m : ℕ} (s : Partition m) (p : Tag → Bool) (b : Fin m)
    (member : p (s b) = true) : 0 < count s p := by
  rw [← selected_card]
  exact Finset.card_pos.mpr ⟨b, by simp [selected, member]⟩

theorem count_zero {m : ℕ} (s : Partition m) (p : Tag → Bool) :
    count s p = 0 ↔ ∀ b, p (s b) = false := by
  rw [← selected_card, Finset.card_eq_zero]
  simp [selected, Finset.eq_empty_iff_forall_notMem]

theorem quarterCounts_empty (m : ℕ) : quarterCounts (fun _ : Fin m => Tag.empty) = ⟨0, 0, 0⟩ := by
  simp [quarterCounts, count, tagCount, Tag.q1, Tag.q2]

theorem q1_decomposition {m : ℕ} (s : Partition m) :
    (quarterCounts s).q1 = tagCount s .quarterOne + tagCount s .quarterBig + tagCount s .quarterOneFive := by
  simp only [quarterCounts, tagCount, count]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases s b <;> decide

theorem q2_decomposition {m : ℕ} (s : Partition m) :
    (quarterCounts s).q2 = tagCount s .quarterTwo + tagCount s .quarterTwoFive := by
  simp only [quarterCounts, tagCount, count]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases s b <;> decide

theorem quarter_pair_available {m : ℕ} (s : Partition m)
    (balanced : (quarterCounts s).Balanced)
    (clean : tagCount s .quarterOneFive ≤ 2 * (quarterCounts s).q2 + 12)
    (noBig : tagCount s .quarterBig = 0)
    (threshold : 2 * (quarterCounts s).q2 + 15 ≤ (quarterCounts s).q1 + (quarterCounts s).halfQ) :
    2 ≤ tagCount s .quarterOne := by
  have available := QuarterCounts.pair_available balanced (tagCount s .quarterOneFive) clean threshold
  have partition := q1_decomposition s
  omega

end BinStretching.Starting
