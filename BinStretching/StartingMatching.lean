module

public import BinStretching.StartingQuarterSteps

/-! # Matching actual quarter bins

Two distinct quarter-big bins and one quarter-pair-five bin are relabeled.
Their physical contents are not changed by matching.
-/

@[expose] public section

namespace BinStretching.Starting

def matchBins {m : ℕ} (s : Partition m) (a b c : Fin m) : Partition m :=
  Function.update (Function.update (Function.update s a .complete) b .complete) c .complete

structure Match {m : ℕ} (s : Partition m) (a b c : Fin m) : Prop where
  first : s a = .quarterBig
  second : s b = .quarterBig
  pair : s c = .quarterTwoFive
  distinct : a ≠ b

theorem Match.first_ne_pair {m : ℕ} {s : Partition m} {a b c : Fin m} (h : Match s a b c) : a ≠ c := by
  intro same
  have := h.first
  rw [same, h.pair] at this
  contradiction

theorem Match.second_ne_pair {m : ℕ} {s : Partition m} {a b c : Fin m} (h : Match s a b c) : b ≠ c := by
  intro same
  have := h.second
  rw [same, h.pair] at this
  contradiction

theorem Match.counts {m : ℕ} {s : Partition m} {a b c : Fin m} (h : Match s a b c) (p : Tag → Bool) :
    count (matchBins s a b c) p + 2 * (if p .quarterBig then 1 else 0) + (if p .quarterTwoFive then 1 else 0) =
      count s p + 3 * (if p .complete then 1 else 0) := by
  have first := count_update s p a .complete
  have second := count_update (Function.update s a .complete) p b .complete
  have third := count_update (Function.update (Function.update s a .complete) b .complete) p c .complete
  simp only [h.first] at first
  simp only [Function.update_of_ne h.distinct.symm, h.second] at second
  simp only [Function.update_of_ne h.second_ne_pair.symm, Function.update_of_ne h.first_ne_pair.symm, h.pair] at third
  change count (Function.update (Function.update (Function.update s a .complete) b .complete) c .complete) p + _ + _ = _
  omega

theorem Match.count_step {m : ℕ} {s : Partition m} {a b c : Fin m} (h : Match s a b c) :
    QuarterCounts.Step (quarterCounts s) (quarterCounts (matchBins s a b c)) := by
  have h1 := h.counts Tag.q1
  have h2 := h.counts Tag.q2
  have hh := h.counts (· == Tag.halfQuarter)
  simp [Tag.q1, Tag.q2] at h1 h2 hh
  have singles : 2 ≤ (quarterCounts s).q1 := by change 2 ≤ count s Tag.q1; omega
  have pair : 0 < (quarterCounts s).q2 := by change 0 < count s Tag.q2; omega
  have eq : quarterCounts (matchBins s a b c) =
      { quarterCounts s with q1 := (quarterCounts s).q1 - 2, q2 := (quarterCounts s).q2 - 1 } := by
    simp only [quarterCounts, tagCount]
    congr 1 <;> omega
  rw [eq]
  exact .matching _ singles pair

theorem Match.preserves {m : ℕ} {s : Partition m} {a b c : Fin m} (h : Match s a b c)
    (balanced : (quarterCounts s).Balanced) : (quarterCounts (matchBins s a b c)).Balanced :=
  h.count_step.preserves balanced

theorem matching_available {m : ℕ} (s : Partition m)
    (twoBig : 2 ≤ tagCount s .quarterBig) (onePair : 0 < tagCount s .quarterTwoFive) :
    ∃ a b c, Match s a b c := by
  have two : 1 < (selected s (· == Tag.quarterBig)).card := by rw [selected_card]; exact twoBig
  obtain ⟨a, ha, b, hb, distinct⟩ := Finset.one_lt_card.mp two
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (selected s (· == Tag.quarterTwoFive)).card by rw [selected_card]; exact onePair)
  simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at ha hb hc
  exact ⟨a, b, c, ha, hb, hc, distinct⟩

inductive QuarterRun {m : ℕ} : Partition m → Partition m → Prop
  | refl (s : Partition m) : QuarterRun s s
  | step {s t u : Partition m} (previous : QuarterRun s t) (step : QuarterStep t u) : QuarterRun s u
  | matching {s t : Partition m} (previous : QuarterRun s t) (a b c : Fin m) (matched : Match t a b c) :
      QuarterRun s (matchBins t a b c)

theorem QuarterRun.preserves {m : ℕ} {s t : Partition m} (run : QuarterRun s t)
    (balanced : (quarterCounts s).Balanced) : (quarterCounts t).Balanced := by
  induction run with
  | refl => exact balanced
  | step previous step ih => exact step.preserves ih
  | matching previous a b c matched ih => exact matched.preserves ih

theorem QuarterRun.trans {m : ℕ} {s t u : Partition m} (first : QuarterRun s t) (second : QuarterRun t u) : QuarterRun s u := by
  induction second with
  | refl => exact first
  | step previous step ih => exact .step ih step
  | matching previous a b c matched ih => exact .matching ih a b c matched

end BinStretching.Starting
