module

public import BinStretching.StartingMatching

/-! # Terminating matching and excess-quarter cleanup

Matching has priority over the excess-quarter transfers, as in Step 3.
Every step removes at least one of the bins counted by the termination
measure. The witnesses are selected from the actual finite bin classes.
-/

@[expose] public section

namespace BinStretching.Starting

def CanMatch {m : ℕ} (s : Partition m) : Prop :=
  2 ≤ tagCount s .quarterBig ∧ 0 < tagCount s .quarterTwoFive

def Normalized {m : ℕ} (s : Partition m) : Prop :=
  ¬CanMatch s ∧ tagCount s .quarterOneFive ≤ 2 * (quarterCounts s).q2 + 12

inductive Normalization {m : ℕ} : Partition m → Partition m → Prop
  | refl (s : Partition m) : Normalization s s
  | matching {s t u : Partition m} (a b c : Fin m) (matched : Match s a b c)
      (eq : t = matchBins s a b c) (later : Normalization t u) : Normalization s u
  | transfer {s t : Partition m} (noMatch : ¬CanMatch s) (b : Fin m)
      (member : s b = .quarterOneFive)
      (excess : 2 * (quarterCounts s).q2 + 12 < tagCount s .quarterOneFive)
      (later : Normalization (Function.update s b .complete) t) : Normalization s t

theorem Normalization.quarterRun {m : ℕ} {s t : Partition m} (h : Normalization s t) : QuarterRun s t := by
  induction h with
  | refl => exact .refl _
  | matching a b c matched eq later ih =>
    subst eq
    exact (QuarterRun.matching (.refl _) a b c matched).trans ih
  | @transfer s0 t0 noMatch b member excess later ih =>
    have above := QuarterCounts.cleanup_admitted _ _ (by have := q1_decomposition s0; omega) excess
    exact (QuarterRun.step (.refl _) (.transfer _ b member above)).trans ih

theorem Normalization.preserves {m : ℕ} {s t : Partition m} (h : Normalization s t)
    (balanced : (quarterCounts s).Balanced) : (quarterCounts t).Balanced :=
  h.quarterRun.preserves balanced

theorem normalization_exists {m : ℕ} (s : Partition m) :
    ∃ t, Normalization s t ∧ Normalized t := by
  classical
  generalize equation : tagCount s .quarterBig + tagCount s .quarterOneFive = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases matching : CanMatch s
    · obtain ⟨a, b, c, matched⟩ := matching_available s matching.1 matching.2
      let next := matchBins s a b c
      have big := matched.counts (· == Tag.quarterBig)
      have five := matched.counts (· == Tag.quarterOneFive)
      simp at big five
      have less : tagCount next .quarterBig + tagCount next .quarterOneFive < n := by
        simp only [tagCount] at *
        dsimp only [next]
        omega
      obtain ⟨t, run, normalized⟩ := ih _ less next rfl
      exact ⟨t, .matching a b c matched rfl run, normalized⟩
    · by_cases clean : tagCount s .quarterOneFive ≤ 2 * (quarterCounts s).q2 + 12
      · exact ⟨s, .refl s, matching, clean⟩
      · have positive : 0 < (selected s (· == Tag.quarterOneFive)).card := by
          rw [selected_card]
          change 0 < tagCount s .quarterOneFive
          omega
        obtain ⟨b, member⟩ := Finset.card_pos.mp positive
        have tag : s b = .quarterOneFive := by simpa [selected] using member
        let next := Function.update s b .complete
        have big := count_update s (· == Tag.quarterBig) b .complete
        have five := count_update s (· == Tag.quarterOneFive) b .complete
        simp [tag] at big five
        have less : tagCount next .quarterBig + tagCount next .quarterOneFive < n := by
          simp only [tagCount] at *
          dsimp only [next]
          omega
        obtain ⟨t, run, normalized⟩ := ih _ less next rfl
        exact ⟨t, .transfer matching b tag (lt_of_not_ge clean) run, normalized⟩

theorem normalized_big_bound {m : ℕ} (s : Partition m)
    (balanced : (quarterCounts s).Balanced) (normalized : Normalized s)
    (priority : 0 < tagCount s .quarterTwo → tagCount s .quarterBig = 0) :
    tagCount s .quarterBig ≤ 15 := by
  have q1 := q1_decomposition s
  have q2 := q2_decomposition s
  have upper := balanced.2.1
  by_cases paired : 0 < tagCount s .quarterTwo
  · rw [priority paired]; omega
  · have noMatch := normalized.1
    unfold CanMatch at noMatch
    omega

end BinStretching.Starting
