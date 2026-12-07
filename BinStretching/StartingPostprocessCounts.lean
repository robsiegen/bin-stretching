module

public import BinStretching.StartingMiddleInvariant

/-! # Counts unaffected by cleanup and swapping -/

@[expose] public section

namespace BinStretching.Starting

theorem count_congr {m : ℕ} (s t : Partition m) (p : Tag → Bool)
    (same : ∀ b, p (s b) = p (t b)) : count s p = count t p := by
  unfold count
  apply Finset.sum_congr rfl
  intro b _; rw [same b]

theorem CompletionRelabel.middle {a b : Tag} (change : CompletionRelabel a b) :
    a.half = b.half ∧ (a == Tag.large) = (b == Tag.large) := by
  rcases change with rfl | ⟨rfl, rfl | rfl | rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem normalizeState_middle {m : ℕ} {s : State m} (before : MiddleInvariant s.tag) :
    MiddleInvariant (normalizeState s).tag := by
  have half := count_congr s.tag (normalizeState s).tag Tag.half (fun b => ((normalizeState_run s).relabels b).middle.1)
  have large := count_congr s.tag (normalizeState s).tag (· == Tag.large) (fun b => ((normalizeState_run s).relabels b).middle.2)
  exact ⟨by rw [← half]; exact before.1, by change count (normalizeState s).tag (· == Tag.large) ≤ 1; rw [← large]; exact before.2⟩

theorem admitQuarter_middle {m : ℕ} {s : State m} (before : MiddleInvariant s.tag) (b : Fin m) :
    MiddleInvariant (admitQuarter s b).tag := by
  classical
  unfold admitQuarter
  split_ifs with guard
  · have half := count_update s.tag Tag.half b .complete
    have large := count_update s.tag (· == Tag.large) b .complete
    simp [guard.1, Tag.half] at half large
    exact ⟨by change count (Function.update s.tag b .complete) Tag.half ≤ 1; rw [half]; exact before.1,
      by change count (Function.update s.tag b .complete) (· == Tag.large) ≤ 1; rw [large]; exact before.2⟩
  · exact before

theorem swapped_count {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b)
    (p : Tag → Bool) (first : p .quarterOne = p .small) (second : p .complete = p .frozen) :
    count (swapped data).tag p = count s.tag p := by
  have left := count_update s.tag p a .small
  have right := count_update (Function.update s.tag a .small) p b .frozen
  rw [Function.update_of_ne data.distinct.symm] at right
  rw [data.firstTag, first] at left
  rw [data.secondTag, second] at right
  change count (Function.update (Function.update s.tag a .small) b .frozen) p = count s.tag p
  omega

theorem swapped_middle {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b)
    (before : MiddleInvariant s.tag) : MiddleInvariant (swapped data).tag := by
  exact ⟨(swapped_count data Tag.half rfl rfl).symm ▸ before.1,
    by change count (swapped data).tag (· == Tag.large) ≤ 1; rw [swapped_count data _ rfl rfl]; exact before.2⟩

theorem swapped_normalized {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b)
    (before : Normalized s.tag) : Normalized (swapped data).tag := by
  have big := swapped_count data (· == Tag.quarterBig) rfl rfl
  have pair := swapped_count data (· == Tag.quarterTwoFive) rfl rfl
  have five := swapped_count data (· == Tag.quarterOneFive) rfl rfl
  have q2 := swapped_count data Tag.q2 rfl rfl
  simp only [Normalized, CanMatch, tagCount, quarterCounts] at before ⊢
  simpa only [big, pair, five, q2] using before

theorem finishSwap_middle {m : ℕ} {ε : ℝ} {s : State m} (before : MiddleInvariant s.tag) (a : Fin m) :
    MiddleInvariant (finishSwap ε s a).tag := by
  classical
  unfold finishSwap
  split_ifs
  · exact swapped_middle _ before
  · exact before

theorem finishSwap_normalized {m : ℕ} {ε : ℝ} {s : State m} (before : Normalized s.tag) (a : Fin m) :
    Normalized (finishSwap ε s a).tag := by
  classical
  unfold finishSwap
  split_ifs
  · exact swapped_normalized _ before
  · exact before

theorem postprocess_middle {m : ℕ} {ε : ℝ} {s : State m} (before : MiddleInvariant s.tag) (choice : Choice m) :
    MiddleInvariant (postprocess ε s choice).tag := by
  classical
  unfold postprocess
  split_ifs with existing
  · exact normalizeState_middle before
  ·
    have middle := normalizeState_middle (admitQuarter_middle before choice.bin)
    unfold postprocessNew
    split_ifs
    · exact finishSwap_middle middle choice.bin
    · exact middle

theorem postprocess_normalized {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) :
    Normalized (postprocess ε s choice).tag := by
  classical
  unfold postprocess
  split_ifs with existing
  · exact normalizeState_normalized s
  ·
    have normalized := normalizeState_normalized (admitQuarter s choice.bin)
    unfold postprocessNew
    split_ifs
    · exact finishSwap_normalized normalized choice.bin
    · exact normalized

end BinStretching.Starting
