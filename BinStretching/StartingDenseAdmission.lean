module

public import BinStretching.StartingDenseRouting

/-! # No cleanup of existing quarter-five bins is needed without quarter-big bins -/

@[expose] public section

namespace BinStretching.Starting

theorem admitQuarter_normalized_near {m : ℕ} (s : State m) (b : Fin m)
    (noBig : tagCount s.tag .quarterBig = 0)
    (near : tagCount s.tag .quarterOneFive ≤ 2 * (quarterCounts s.tag).q2 + 13)
    (unchanged : s.tag b ≠ .quarterOneFive →
      tagCount s.tag .quarterOneFive ≤ 2 * (quarterCounts s.tag).q2 + 12) :
    Normalized (admitQuarter s b).tag := by
  have big := admitQuarter_count_preserved s b (· == Tag.quarterBig) rfl
  have noMatch : ¬CanMatch (admitQuarter s b).tag := by
    unfold CanMatch
    change ¬(2 ≤ count (admitQuarter s b).tag (· == Tag.quarterBig) ∧ _)
    rw [big]
    change ¬(2 ≤ tagCount s.tag .quarterBig ∧ _)
    omega
  refine ⟨noMatch, ?_⟩
  unfold admitQuarter
  split_ifs with guard
  · have five := count_update s.tag (· == Tag.quarterOneFive) b .complete
    have pairs := count_update s.tag Tag.q2 b .complete
    simp [guard.1, Tag.q2] at five pairs
    simp only [relabel, quarterCounts, tagCount]
    simp only [quarterCounts, tagCount] at near
    omega
  · by_cases selected : s.tag b = .quarterOneFive
    · have bound : (quarterCounts s.tag).q1 + (quarterCounts s.tag).halfQ ≤
          2 * (quarterCounts s.tag).q2 + 12 := by
        by_contra above
        exact guard ⟨selected, by omega⟩
      have partition := q1_decomposition s.tag
      omega
    · exact unchanged selected

theorem dispatch_admitted_normalized {m : ℕ} {ε x : ℝ} {s : State m}
    (before : Normalized s.tag) (noBig : tagCount s.tag .quarterBig = 0)
    (noLow : count s.tag Tag.lowStart = 0)
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    Normalized (admitQuarter (put s choice.bin x choice.target) choice.bin).tag := by
  have pairs := dispatch_q2_mono choice found
  have five := count_update s.tag (· == Tag.quarterOneFive) choice.bin choice.target
  have clean := before.2
  apply admitQuarter_normalized_near _ _ (dispatch_no_quarterBig noBig noLow choice found)
  · simp only [put, tagCount] at *
    split_ifs at five <;> omega
  · intro notFive
    have target : choice.target ≠ .quarterOneFive := by simpa only [put, Function.update_self] using notFive
    have flag : (choice.target == Tag.quarterOneFive) = false := by simp [target]
    simp only [flag, Bool.false_eq_true, ite_false, Nat.add_zero] at five
    simp only [put, tagCount] at *
    split_ifs at five <;> omega

end BinStretching.Starting
