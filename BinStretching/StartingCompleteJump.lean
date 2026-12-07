module

public import BinStretching.StartingEmptyHistory

/-! # At most three new complete bins per starting-phase arrival -/

@[expose] public section

namespace BinStretching.Starting

theorem Normalization.complete_quarter_counts {m : ℕ} {s t : Partition m} (run : Normalization s t) :
    count t Tag.completeBin + tagCount t .quarterBig = count s Tag.completeBin + tagCount s .quarterBig ∧
      count t Tag.completeBin + 2 * tagCount t .quarterTwoFive =
        count s Tag.completeBin + 2 * tagCount s .quarterTwoFive := by
  induction run with
  | refl => exact ⟨rfl, rfl⟩
  | @matching s t u a b c matched eq later ih =>
    subst eq
    have complete := matched.counts Tag.completeBin
    have big := matched.counts (· == Tag.quarterBig)
    have pair := matched.counts (· == Tag.quarterTwoFive)
    simp [Tag.completeBin] at complete big pair
    simp only [tagCount] at ih ⊢
    constructor <;> omega
  | @transfer s t noMatch b member excess later ih =>
    have complete := count_update s Tag.completeBin b .complete
    have big := count_update s (· == Tag.quarterBig) b .complete
    have pair := count_update s (· == Tag.quarterTwoFive) b .complete
    simp [member, Tag.completeBin] at complete big pair
    simp only [tagCount] at ih ⊢
    constructor <;> omega

theorem admitQuarter_count_preserved {m : ℕ} (s : State m) (b : Fin m) (p : Tag → Bool)
    (same : p .quarterOneFive = p .complete) : count (admitQuarter s b).tag p = count s.tag p := by
  unfold admitQuarter
  split_ifs with guard
  · have update := count_update s.tag p b .complete
    rw [guard.1, same] at update
    change count (Function.update s.tag b .complete) p = count s.tag p
    omega
  · rfl

theorem finishSwap_count_preserved {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) (p : Tag → Bool)
    (first : p .quarterOne = p .small) (second : p .complete = p .frozen) :
    count (finishSwap ε s b).tag p = count s.tag p := by
  unfold finishSwap
  split_ifs
  · exact swapped_count _ p first second
  · rfl

theorem postprocess_complete_quarter_counts {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) :
    count (postprocess ε s choice).tag Tag.completeBin + tagCount (postprocess ε s choice).tag .quarterBig =
      count s.tag Tag.completeBin + tagCount s.tag .quarterBig ∧
    count (postprocess ε s choice).tag Tag.completeBin + 2 * tagCount (postprocess ε s choice).tag .quarterTwoFive =
      count s.tag Tag.completeBin + 2 * tagCount s.tag .quarterTwoFive := by
  classical
  unfold postprocess
  split_ifs
  · exact (normalizeState_run s).complete_quarter_counts
  · have normalized := (normalizeState_run (admitQuarter s choice.bin)).complete_quarter_counts
    have complete := admitQuarter_count_preserved s choice.bin Tag.completeBin rfl
    have big := admitQuarter_count_preserved s choice.bin (· == Tag.quarterBig) rfl
    have pair := admitQuarter_count_preserved s choice.bin (· == Tag.quarterTwoFive) rfl
    simp only [tagCount] at normalized ⊢
    rw [complete, big, pair] at normalized
    unfold postprocessNew
    split_ifs
    · rw [finishSwap_count_preserved ε _ _ Tag.completeBin rfl rfl,
        finishSwap_count_preserved ε _ _ (· == Tag.quarterBig) rfl rfl,
        finishSwap_count_preserved ε _ _ (· == Tag.quarterTwoFive) rfl rfl]
      exact normalized
    · exact normalized

theorem advance_complete_count_upper {m : ℕ} {ε x : ℝ} {s t : State m}
    (normalized : Normalized s.tag) (step : advance ε s x = some t) :
    count t.tag Tag.completeBin ≤ count s.tag Tag.completeBin + 3 := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    have after := postprocess_complete_quarter_counts ε (put s choice.bin x choice.target) choice
    have updateBound (p : Tag → Bool) :
        count (Function.update s.tag choice.bin choice.target) p ≤ count s.tag p + 1 := by
      have update := count_update s.tag p choice.bin choice.target
      split_ifs at update <;> omega
    have complete := updateBound Tag.completeBin
    have big := updateBound (· == Tag.quarterBig)
    have pair := updateBound (· == Tag.quarterTwoFive)
    have noMatch := normalized.1
    unfold CanMatch at noMatch
    simp only [tagCount] at after noMatch
    simp only [put] at after ⊢
    omega

end BinStretching.Starting
