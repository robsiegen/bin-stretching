module

public import BinStretching.StartingSourceCreation

/-! # Origins of unfinished quarter bins through postprocessing -/

@[expose] public section

namespace BinStretching.Starting

theorem CompletionRelabel.unfinished {a b : Tag} (change : CompletionRelabel a b)
    (unfinished : b = .quarterOne ∨ b = .quarterTwo) : a = b := by
  rcases change with same | ⟨after, _⟩
  · exact same
  · rw [after] at unfinished; simp at unfinished

theorem admitQuarter_unfinished_origin {m : ℕ} (s : State m) (a b : Fin m)
    (unfinished : (admitQuarter s a).tag b = .quarterOne ∨ (admitQuarter s a).tag b = .quarterTwo) :
    s.tag b = (admitQuarter s a).tag b := by
  classical
  unfold admitQuarter at unfinished ⊢
  split_ifs at unfinished ⊢ with transfer
  · exact (transfer_relabels s.tag a transfer.1 b).unfinished unfinished
  · rfl

theorem normalizeState_unfinished_origin {m : ℕ} (s : State m) (b : Fin m)
    (unfinished : (normalizeState s).tag b = .quarterOne ∨ (normalizeState s).tag b = .quarterTwo) :
    s.tag b = (normalizeState s).tag b :=
  ((normalizeState_run s).relabels b).unfinished unfinished

theorem swapped_unfinished_origin {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (data : SwapData ε s a b) (i : Fin m)
    (unfinished : (swapped data).tag i = .quarterOne ∨ (swapped data).tag i = .quarterTwo) :
    s.tag i = (swapped data).tag i := by
  by_cases second : i = b
  · subst i; simp [swapped] at unfinished
  by_cases first : i = a
  · subst i; simp [swapped, second] at unfinished
  · simp only [swapped, Function.update_of_ne first, Function.update_of_ne second]

theorem finishSwap_unfinished_origin {m : ℕ} (ε : ℝ) (s : State m) (a b : Fin m)
    (unfinished : (finishSwap ε s a).tag b = .quarterOne ∨ (finishSwap ε s a).tag b = .quarterTwo) :
    s.tag b = (finishSwap ε s a).tag b := by
  classical
  unfold finishSwap at unfinished ⊢
  split_ifs at unfinished ⊢
  · exact swapped_unfinished_origin _ b unfinished
  · rfl

theorem postprocess_unfinished_origin {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) (b : Fin m)
    (unfinished : (postprocess ε s choice).tag b = .quarterOne ∨ (postprocess ε s choice).tag b = .quarterTwo) :
    s.tag b = (postprocess ε s choice).tag b := by
  classical
  unfold postprocess at unfinished ⊢
  split_ifs at unfinished ⊢
  · exact normalizeState_unfinished_origin s b unfinished
  · unfold postprocessNew at unfinished ⊢
    split_ifs at unfinished ⊢
    · have swapped := finishSwap_unfinished_origin ε _ choice.bin b unfinished
      have beforeSwap := unfinished
      rw [← swapped] at beforeSwap
      have normalized := normalizeState_unfinished_origin _ b beforeSwap
      have beforeNormalize := beforeSwap
      rw [← normalized] at beforeNormalize
      exact (admitQuarter_unfinished_origin s choice.bin b beforeNormalize).trans (normalized.trans swapped)
    · have normalized := normalizeState_unfinished_origin _ b unfinished
      have beforeNormalize := unfinished
      rw [← normalized] at beforeNormalize
      exact (admitQuarter_unfinished_origin s choice.bin b beforeNormalize).trans normalized

theorem dispatch_unfinished_target {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice)
    (unfinished : choice.target = .quarterOne ∨ choice.target = .quarterTwo) :
    (choice.target = .quarterOne ∧ choice.rule = .quarterEmpty) ∨
      (choice.target = .quarterTwo ∧ s.tag choice.bin = .quarterOne) := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  obtain ⟨_, eligible, target, rule⟩ := runQuery_spec ε s x query choice selected
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals rw [target] at unfinished
    all_goals try simp at unfinished
    · cases tag : s.tag choice.bin <;> simp_all [Tag.availableComplete]
    all_goals cases kind : classify ε x <;> cases tag : s.tag choice.bin <;> simp_all [completionTarget]
  · generalize classify ε x = kind at second
    cases kind <;> simp only [stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals try (split_ifs at target)
    all_goals simp_all

end BinStretching.Starting
