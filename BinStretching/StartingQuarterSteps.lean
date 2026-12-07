module

public import BinStretching.StartingPartition

/-! # Quarter-count effects of concrete bin relabelings

The guards use counts of actual finite sets. Matching names three distinct
physical bins, rather than subtracting abstract counts without witnesses.
-/

@[expose] public section

namespace BinStretching.Starting

def sameQuarterRole (a b : Tag) : Prop :=
  a.q1 = b.q1 ∧ a.q2 = b.q2 ∧ (a == Tag.halfQuarter) = (b == Tag.halfQuarter)

theorem quarterCounts_stable {m : ℕ} (s : Partition m) (b : Fin m) (tag : Tag)
    (same : sameQuarterRole (s b) tag) : quarterCounts (Function.update s b tag) = quarterCounts s := by
  have h1 := count_update s Tag.q1 b tag
  have h2 := count_update s Tag.q2 b tag
  have hh := count_update s (· == Tag.halfQuarter) b tag
  rcases same with ⟨h1same, h2same, hhsame⟩
  rw [h1same] at h1
  rw [h2same] at h2
  rw [hhsame] at hh
  unfold quarterCounts tagCount
  congr 1 <;> omega

inductive QuarterStep {m : ℕ} : Partition m → Partition m → Prop
  | stable (s : Partition m) (b : Fin m) (tag : Tag) (same : sameQuarterRole (s b) tag) :
      QuarterStep s (Function.update s b tag)
  | newSingle (s : Partition m) (b : Fin m) (empty : s b = .empty)
      (below : (quarterCounts s).q1 + (quarterCounts s).halfQ < 2 * (quarterCounts s).q2 + 15) :
      QuarterStep s (Function.update s b .quarterOne)
  | newHalfQuarter (s : Partition m) (b : Fin m) (bare : s b = .halfBare)
      (noHalfQ : (quarterCounts s).halfQ = 0)
      (below : (quarterCounts s).q1 + (quarterCounts s).halfQ < 2 * (quarterCounts s).q2 + 15) :
      QuarterStep s (Function.update s b .halfQuarter)
  | pair (s : Partition m) (b : Fin m) (single : s b = .quarterOne)
      (threshold : 2 * (quarterCounts s).q2 + 15 ≤ (quarterCounts s).q1 + (quarterCounts s).halfQ) :
      QuarterStep s (Function.update s b .quarterTwo)
  | toHalf (s : Partition m) (b : Fin m) (single : s b = .quarterOne)
      (noHalfQ : (quarterCounts s).halfQ = 0) :
      QuarterStep s (Function.update s b .halfQuarter)
  | fromHalf (s : Partition m) (b : Fin m) (half : s b = .halfQuarter)
      (oneHalfQ : (quarterCounts s).halfQ = 1) :
      QuarterStep s (Function.update s b .quarterOneFive)
  | transfer (s : Partition m) (b : Fin m) (complete : s b = .quarterOneFive)
      (above : 2 * (quarterCounts s).q2 + 12 < (quarterCounts s).q1 + (quarterCounts s).halfQ) :
      QuarterStep s (Function.update s b .complete)

theorem QuarterStep.count_step {m : ℕ} {s t : Partition m} (step : QuarterStep s t) :
    QuarterCounts.Step (quarterCounts s) (quarterCounts t) := by
  cases step with
  | stable b tag same => rw [quarterCounts_stable s b tag same]; exact .unchanged _
  | newSingle b empty below =>
    have h1 := count_update s Tag.q1 b .quarterOne
    have h2 := count_update s Tag.q2 b .quarterOne
    have hh := count_update s (· == Tag.halfQuarter) b .quarterOne
    simp [empty, Tag.q1, Tag.q2] at h1 h2 hh
    have eq : quarterCounts (Function.update s b .quarterOne) = { quarterCounts s with q1 := (quarterCounts s).q1 + 1 } := by
      simp only [quarterCounts, tagCount]; congr 1
    rw [eq]
    exact .newSingle _ below
  | newHalfQuarter b bare noHalfQ below =>
    have h1 := count_update s Tag.q1 b .halfQuarter
    have h2 := count_update s Tag.q2 b .halfQuarter
    have hh := count_update s (· == Tag.halfQuarter) b .halfQuarter
    simp [bare, Tag.q1, Tag.q2] at h1 h2 hh
    have eq : quarterCounts (Function.update s b .halfQuarter) = { quarterCounts s with halfQ := 1 } := by
      simp only [quarterCounts, tagCount] at *; congr 1; omega
    rw [eq]
    exact .newHalfQuarter _ noHalfQ below
  | pair b single threshold =>
    have h1 := count_update s Tag.q1 b .quarterTwo
    have h2 := count_update s Tag.q2 b .quarterTwo
    have hh := count_update s (· == Tag.halfQuarter) b .quarterTwo
    simp [single, Tag.q1, Tag.q2] at h1 h2 hh
    have positive : 0 < (quarterCounts s).q1 := by
      exact count_positive s Tag.q1 b (by simp [single, Tag.q1])
    have eq : quarterCounts (Function.update s b .quarterTwo) =
        { quarterCounts s with q1 := (quarterCounts s).q1 - 1, q2 := (quarterCounts s).q2 + 1 } := by
      simp only [quarterCounts, tagCount]; congr 1; omega
    rw [eq]
    exact .pair _ threshold positive
  | toHalf b single noHalfQ =>
    have h1 := count_update s Tag.q1 b .halfQuarter
    have h2 := count_update s Tag.q2 b .halfQuarter
    have hh := count_update s (· == Tag.halfQuarter) b .halfQuarter
    simp [single, Tag.q1, Tag.q2] at h1 h2 hh
    have positive : 0 < (quarterCounts s).q1 := by
      exact count_positive s Tag.q1 b (by simp [single, Tag.q1])
    have eq : quarterCounts (Function.update s b .halfQuarter) =
        { quarterCounts s with q1 := (quarterCounts s).q1 - 1, halfQ := 1 } := by
      simp only [quarterCounts, tagCount] at *; congr 1 <;> omega
    rw [eq]
    exact .toHalf _ noHalfQ positive
  | fromHalf b half oneHalfQ =>
    have h1 := count_update s Tag.q1 b .quarterOneFive
    have h2 := count_update s Tag.q2 b .quarterOneFive
    have hh := count_update s (· == Tag.halfQuarter) b .quarterOneFive
    simp [half, Tag.q1, Tag.q2] at h1 h2 hh
    have eq : quarterCounts (Function.update s b .quarterOneFive) =
        { quarterCounts s with q1 := (quarterCounts s).q1 + 1, halfQ := 0 } := by
      simp only [quarterCounts, tagCount] at *; congr 1; omega
    rw [eq]
    exact .fromHalf _ oneHalfQ
  | transfer b complete above =>
    have h1 := count_update s Tag.q1 b .complete
    have h2 := count_update s Tag.q2 b .complete
    have hh := count_update s (· == Tag.halfQuarter) b .complete
    simp [complete, Tag.q1, Tag.q2] at h1 h2 hh
    have positive : 0 < (quarterCounts s).q1 := by
      exact count_positive s Tag.q1 b (by simp [complete, Tag.q1])
    have eq : quarterCounts (Function.update s b .complete) = { quarterCounts s with q1 := (quarterCounts s).q1 - 1 } := by
      simp only [quarterCounts, tagCount]; congr 1; omega
    rw [eq]
    exact .transfer _ positive above

theorem QuarterStep.preserves {m : ℕ} {s t : Partition m} (step : QuarterStep s t)
    (balanced : (quarterCounts s).Balanced) : (quarterCounts t).Balanced :=
  step.count_step.preserves balanced

end BinStretching.Starting
