module

public import BinStretching.StartingNiceDispatch

/-! # At most four exceptional bins in a prescribed starting-phase run -/

@[expose] public section

namespace BinStretching.Starting

theorem CompletionRelabel.nice {a b : Tag} (change : CompletionRelabel a b) :
    a.pendingNice = b.pendingNice ∧ (a == Tag.niceTwo) = (b == Tag.niceTwo) := by
  rcases change with rfl | ⟨rfl, rfl | rfl | rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem normalizeState_nice {m : ℕ} {s : State m} (before : NiceInvariant s.tag) :
    NiceInvariant (normalizeState s).tag := by
  have pending := count_congr s.tag (normalizeState s).tag Tag.pendingNice (fun b => ((normalizeState_run s).relabels b).nice.1)
  have two := count_congr s.tag (normalizeState s).tag (· == Tag.niceTwo) (fun b => ((normalizeState_run s).relabels b).nice.2)
  exact ⟨by rw [← pending]; exact before.1,
    by change count (normalizeState s).tag (· == Tag.niceTwo) ≤ 1; rw [← two]; exact before.2⟩

theorem admitQuarter_nice {m : ℕ} {s : State m} (before : NiceInvariant s.tag) (b : Fin m) :
    NiceInvariant (admitQuarter s b).tag := by
  classical
  unfold admitQuarter
  split_ifs
  · exact before.update_noNew _ _ (by simp [Tag.pendingNice]) (by simp)
  · exact before

theorem swapped_nice {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b)
    (before : NiceInvariant s.tag) : NiceInvariant (swapped data).tag := by
  exact ⟨(swapped_count data Tag.pendingNice rfl rfl).symm ▸ before.1,
    by change count (swapped data).tag (· == Tag.niceTwo) ≤ 1; rw [swapped_count data _ rfl rfl]; exact before.2⟩

theorem finishSwap_nice {m : ℕ} {ε : ℝ} {s : State m} (before : NiceInvariant s.tag) (a : Fin m) :
    NiceInvariant (finishSwap ε s a).tag := by
  classical
  unfold finishSwap
  split_ifs
  · exact swapped_nice _ before
  · exact before

theorem postprocess_nice {m : ℕ} {ε : ℝ} {s : State m} (before : NiceInvariant s.tag) (choice : Choice m) :
    NiceInvariant (postprocess ε s choice).tag := by
  classical
  unfold postprocess
  split_ifs with existing
  · exact normalizeState_nice before
  ·
    have nice := normalizeState_nice (admitQuarter_nice before choice.bin)
    unfold postprocessNew
    split_ifs
    · exact finishSwap_nice nice choice.bin
    · exact nice

theorem initial_nice (m : ℕ) : NiceInvariant (initial m).tag := by
  simp [NiceInvariant, initial, count, tagCount, Tag.pendingNice]

theorem advance_nice {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s t : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (before : NiceInvariant s.tag) (step : advance ε s x = some t) : NiceInvariant t.tag := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact postprocess_nice (dispatch_nice ready hε before choice found) choice


theorem exceptional_decomposition {m : ℕ} (s : Partition m) :
    count s Tag.exceptional = count s Tag.half + tagCount s .large + count s Tag.pendingNice := by
  simp only [tagCount, count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _; cases s b <;> decide

theorem exceptional_bound {m : ℕ} {s : Partition m} (middle : MiddleInvariant s) (nice : NiceInvariant s) :
    count s Tag.exceptional ≤ 4 := by
  rw [exceptional_decomposition]
  have := middle.1
  have := middle.2
  have := nice.1
  omega


end BinStretching.Starting
