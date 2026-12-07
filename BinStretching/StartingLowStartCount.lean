module

public import BinStretching.StartingHeavyDispatch

/-! # Postprocessing preserves the number of small and single-quarter bins -/

@[expose] public section

namespace BinStretching.Starting

theorem relabel_lowStart_count {m : ℕ} (s : State m) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) :
    count (relabel s tags).tag Tag.lowStart = count s.tag Tag.lowStart :=
  (count_congr s.tag tags Tag.lowStart (fun b => (changes b).bare.2)).symm

theorem normalizeState_lowStart_count {m : ℕ} (s : State m) :
    count (normalizeState s).tag Tag.lowStart = count s.tag Tag.lowStart :=
  relabel_lowStart_count s _ (normalizeState_run s).relabels

theorem admitQuarter_lowStart_count {m : ℕ} (s : State m) (b : Fin m) :
    count (admitQuarter s b).tag Tag.lowStart = count s.tag Tag.lowStart := by
  unfold admitQuarter
  split_ifs with guard
  · exact relabel_lowStart_count s _ (transfer_relabels s.tag b guard.1)
  · rfl

theorem finishSwap_lowStart_count {m : ℕ} (ε : ℝ) (s : State m) (a : Fin m) :
    count (finishSwap ε s a).tag Tag.lowStart = count s.tag Tag.lowStart := by
  unfold finishSwap
  split_ifs
  · exact swapped_count _ Tag.lowStart rfl rfl
  · rfl

theorem postprocess_lowStart_count {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) :
    count (postprocess ε s choice).tag Tag.lowStart = count s.tag Tag.lowStart := by
  classical
  unfold postprocess
  split_ifs
  · exact normalizeState_lowStart_count s
  · unfold postprocessNew
    split_ifs
    · rw [finishSwap_lowStart_count, normalizeState_lowStart_count, admitQuarter_lowStart_count]
    · rw [normalizeState_lowStart_count, admitQuarter_lowStart_count]

end BinStretching.Starting
