module

public import BinStretching.StartingPriorityDispatch

/-! # The bound of fifteen unmatched quarter-big bins -/

@[expose] public section

namespace BinStretching.Starting

theorem tagCount_zero_iff {m : ℕ} (s : Partition m) (tag : Tag) :
    tagCount s tag = 0 ↔ ∀ b, s b ≠ tag := by
  simpa only [tagCount, beq_eq_false_iff_ne] using count_zero s (· == tag)

theorem QuarterPriority.mono {m : ℕ} {s t : Partition m} (before : QuarterPriority s)
    (pairs : ∀ b, t b = .quarterTwo → s b = .quarterTwo)
    (bigs : ∀ b, t b = .quarterBig → s b = .quarterBig) : QuarterPriority t := by
  rcases before with none | none
  · left
    exact (tagCount_zero_iff t _).mpr (fun b same => (tagCount_zero_iff s _).mp none b (pairs b same))
  · right
    exact (tagCount_zero_iff t _).mpr (fun b same => (tagCount_zero_iff s _).mp none b (bigs b same))

theorem CompletionRelabel.quarterPriority {a b : Tag} (change : CompletionRelabel a b) :
    (b = .quarterTwo → a = .quarterTwo) ∧ (b = .quarterBig → a = .quarterBig) := by
  rcases change with rfl | ⟨rfl, _⟩ <;> simp

theorem normalizeState_priority {m : ℕ} {s : State m} (before : QuarterPriority s.tag) :
    QuarterPriority (normalizeState s).tag :=
  before.mono (fun b => ((normalizeState_run s).relabels b).quarterPriority.1)
    (fun b => ((normalizeState_run s).relabels b).quarterPriority.2)

theorem admitQuarter_priority {m : ℕ} {s : State m} (before : QuarterPriority s.tag) (b : Fin m) :
    QuarterPriority (admitQuarter s b).tag := by
  classical
  unfold admitQuarter
  split_ifs
  · exact before.update _ _ (by simp) (by simp)
  · exact before

theorem swapped_priority {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b)
    (before : QuarterPriority s.tag) : QuarterPriority (swapped data).tag := by
  have pairs := swapped_count data (· == Tag.quarterTwo) rfl rfl
  have bigs := swapped_count data (· == Tag.quarterBig) rfl rfl
  simp only [QuarterPriority, tagCount] at before ⊢
  simpa only [pairs, bigs] using before

theorem finishSwap_priority {m : ℕ} {ε : ℝ} {s : State m} (before : QuarterPriority s.tag) (a : Fin m) :
    QuarterPriority (finishSwap ε s a).tag := by
  classical
  unfold finishSwap
  split_ifs
  · exact swapped_priority _ before
  · exact before

theorem postprocess_priority {m : ℕ} {ε : ℝ} {s : State m} (before : QuarterPriority s.tag) (choice : Choice m) :
    QuarterPriority (postprocess ε s choice).tag := by
  classical
  unfold postprocess
  split_ifs with existing
  · exact normalizeState_priority before
  ·
    have priority := normalizeState_priority (admitQuarter_priority before choice.bin)
    unfold postprocessNew
    split_ifs
    · exact finishSwap_priority priority choice.bin
    · exact priority

theorem initial_priority (m : ℕ) : QuarterPriority (initial m).tag := by
  left; simp [initial, tagCount, count]

theorem advance_priority {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s t : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (before : QuarterPriority s.tag) (step : advance ε s x = some t) : QuarterPriority t.tag := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact postprocess_priority (dispatch_priority ready hε before choice found) choice



end BinStretching.Starting
