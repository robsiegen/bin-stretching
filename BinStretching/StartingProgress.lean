module

public import BinStretching.StartingBalanced

/-! # The prescribed dispatcher succeeds while an empty bin remains

The quarter-pair branch may not open an empty bin. Its availability follows
from the actual quarter balance and the cleanup invariant, together with
Step 1's priority for a bin containing a quarter and a big item.
-/

@[expose] public section

namespace BinStretching.Starting

theorem Ready.quarter_fits_single {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.quarter.Range ε x) (b : Fin m) (single : s.tag b = .quarterOne) :
    s.assigned b + x ≤ 18 - 2 * ε := by
  have contents := ready.contents b
  rw [single] at contents
  have level := contents.quarterOne_level
  have upper := ready.upper b (by simp [single])
  linarith [size.2, level.2, hε.1]

theorem Ready.quarter_fits_big {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (size : ItemKind.quarter.Range ε x) (b : Fin m) (big : s.tag b = .quarterBig) :
    s.assigned b + x ≤ 18 - 2 * ε := by
  have contents := ready.contents b
  rw [big] at contents
  obtain ⟨q, y, qsize, ysize, packed⟩ := contents
  have upper := ready.upper b (by simp [big])
  rw [packed] at upper
  simp only [List.sum_cons, List.sum_nil] at upper
  linarith [size.2, qsize.2, ysize.2]

theorem stepOne_no_quarterBig {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (size : ItemKind.quarter.Range ε x)
    (failed : runQueries ε s x (stepOneQueries ε s .quarter x) = none) : tagCount s.tag .quarterBig = 0 := by
  apply (count_zero s.tag (· == Tag.quarterBig)).mpr
  intro b
  by_contra nonzero
  have tag : s.tag b = .quarterBig := by simpa using nonzero
  have fits := ready.quarter_fits_big size b tag
  have query := (runQueries_none ε s x _).mp failed
    ⟨.quarterBigPriority, false, fun i => ItemKind.quarter ≠ .small ∧ s.tag i = .quarterBig, fun _ => .quarterOneFive⟩
    (by simp [stepOneQueries])
  exact (runQuery_none ε s x _).mp query b (by simp [accepted, tag, fits])

theorem dispatch_none_parts {m : ℕ} {ε x : ℝ} {s : State m} (failed : dispatch ε s x = none) :
    runQueries ε s x (stepOneQueries ε s (classify ε x) x) = none ∧
    runQueries ε s x (stepTwoQueries ε s x (classify ε x)) = none := by
  unfold dispatch at failed
  rw [runQueries_append] at failed
  cases first : runQueries ε s x (stepOneQueries ε s (classify ε x) x) with
  | none => simpa only [first, Option.orElse_none] using And.intro first failed
  | some choice => simp [first] at failed

theorem dispatch_progress {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : x ≤ 12) (balanced : (quarterCounts s.tag).Balanced)
    (normalized : Normalized s.tag) (empty : ∃ b, s.tag b = .empty) : ∃ choice, dispatch ε s x = some choice := by
  cases found : dispatch ε s x with
  | some choice => exact ⟨choice, rfl⟩
  | none =>
    exfalso
    obtain ⟨first, second⟩ := dispatch_none_parts found
    obtain ⟨a, empty⟩ := empty
    have zero := ready.empty_assigned a empty
    have fits : s.assigned a + x ≤ 18 - 2 * ε := by linarith [hε.2]
    have range := classify_range ε x
    have rejectFirst := (runQueries_none ε s x _).mp first
    have rejectSecond := (runQueries_none ε s x _).mp second
    cases kind : classify ε x <;> rw [kind] at range first second rejectFirst rejectSecond
    · have failed := rejectSecond ⟨.smallEmpty, false, fun b => s.tag b = .empty, fun _ => .small⟩ (by simp [stepTwoQueries])
      exact (runQuery_none ε s x _).mp failed a (by simp [accepted, empty, fits])
    · by_cases threshold : 2 * (quarterCounts s.tag).q2 + 15 ≤ (quarterCounts s.tag).q1 + (quarterCounts s.tag).halfQ
      · have noBig := stepOne_no_quarterBig ready range first
        have pairs := quarter_pair_available s.tag balanced normalized.2 noBig threshold
        have positive : 0 < (selected s.tag (· == Tag.quarterOne)).card := by rw [selected_card]; change 0 < tagCount s.tag .quarterOne; omega
        obtain ⟨b, member⟩ := Finset.card_pos.mp positive
        have single : s.tag b = .quarterOne := by simpa [selected] using member
        have pairFits := ready.quarter_fits_single hε range b single
        have failed := rejectSecond ⟨.quarterPair, false, fun b => s.tag b = .quarterOne, fun _ => .quarterTwo⟩
          (by simp [stepTwoQueries, threshold])
        exact (runQuery_none ε s x _).mp failed b (by simp [accepted, single, pairFits])
      · have failed := rejectSecond ⟨.quarterEmpty, false, fun b => s.tag b = .empty, fun _ => .quarterOne⟩
          (by simp [stepTwoQueries, threshold])
        exact (runQuery_none ε s x _).mp failed a (by simp [accepted, empty, fits])
    · have failed := rejectSecond ⟨.niceEmpty, false, fun b => s.tag b = .empty, fun _ => .niceOne⟩ (by simp [stepTwoQueries])
      exact (runQuery_none ε s x _).mp failed a (by simp [accepted, empty, fits])
    · have failed := rejectSecond ⟨.halfEmpty, false, fun b => s.tag b = .empty, fun _ => .halfBare⟩ (by simp [stepTwoQueries])
      exact (runQuery_none ε s x _).mp failed a (by simp [accepted, empty, fits])
    · have failed := rejectSecond ⟨.largeEmpty, false, fun b => s.tag b = .empty, fun _ => .large⟩ (by simp [stepTwoQueries])
      exact (runQuery_none ε s x _).mp failed a (by simp [accepted, empty, fits])
    · have complete := dominant_complete hε range.1 (s.virtual a)
      have failed := rejectFirst ⟨.bestComplete, true, fun b => canComplete ε s .big x b ∧ ¬(ItemKind.big = .half ∧ s.tag b = .large),
        fun b => completionTarget .big (s.tag b)⟩ (by simp [stepOneQueries])
      exact (runQuery_none ε s x _).mp failed a (by simp [accepted, canComplete, empty, niceAllowed, Tag.completeBin, complete, fits])
    · have dominant : 9 - ε < x := by change 10 + 6 * ε < x at range; linarith [hε.1]
      have complete := dominant_complete hε dominant (s.virtual a)
      have failed := rejectFirst ⟨.bestComplete, true, fun b => canComplete ε s .top x b ∧ ¬(ItemKind.top = .half ∧ s.tag b = .large),
        fun b => completionTarget .top (s.tag b)⟩ (by simp [stepOneQueries])
      exact (runQuery_none ε s x _).mp failed a (by simp [accepted, canComplete, empty, niceAllowed, Tag.completeBin, complete, fits])

end BinStretching.Starting
