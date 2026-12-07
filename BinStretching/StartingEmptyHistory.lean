module

public import BinStretching.StartingSimpleFillUp

/-! # One starting-phase item consumes at most one empty bin -/

@[expose] public section

namespace BinStretching.Starting

theorem CompletionRelabel.empty {a b : Tag} (change : CompletionRelabel a b) :
    (a == Tag.empty) = (b == Tag.empty) := by
  rcases change with rfl | ⟨rfl, rfl | rfl | rfl⟩ <;> rfl

theorem relabel_empty_count {m : ℕ} (s : State m) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) :
    tagCount (relabel s tags).tag .empty = tagCount s.tag .empty :=
  (count_congr s.tag tags (· == Tag.empty) (fun b => (changes b).empty)).symm

theorem normalizeState_empty_count {m : ℕ} (s : State m) :
    tagCount (normalizeState s).tag .empty = tagCount s.tag .empty :=
  relabel_empty_count s _ (normalizeState_run s).relabels

theorem admitQuarter_empty_count {m : ℕ} (s : State m) (b : Fin m) :
    tagCount (admitQuarter s b).tag .empty = tagCount s.tag .empty := by
  unfold admitQuarter
  split_ifs with guard
  · exact relabel_empty_count s _ (transfer_relabels s.tag b guard.1)
  · rfl

theorem finishSwap_empty_count {m : ℕ} (ε : ℝ) (s : State m) (a : Fin m) :
    tagCount (finishSwap ε s a).tag .empty = tagCount s.tag .empty := by
  unfold finishSwap
  split_ifs
  · exact swapped_count _ (· == Tag.empty) rfl rfl
  · rfl

theorem postprocess_empty_count {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) :
    tagCount (postprocess ε s choice).tag .empty = tagCount s.tag .empty := by
  classical
  unfold postprocess
  split_ifs
  · exact normalizeState_empty_count s
  · unfold postprocessNew
    split_ifs
    · rw [finishSwap_empty_count, normalizeState_empty_count, admitQuarter_empty_count]
    · rw [normalizeState_empty_count, admitQuarter_empty_count]

theorem advance_empty_count {m : ℕ} {ε x : ℝ} {s t : State m} (step : advance ε s x = some t) :
    tagCount s.tag .empty ≤ tagCount t.tag .empty + 1 := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    rw [postprocess_empty_count]
    have counts := count_update s.tag (· == Tag.empty) choice.bin choice.target
    change count s.tag (· == Tag.empty) ≤ count (Function.update s.tag choice.bin choice.target) (· == Tag.empty) + 1
    split_ifs at counts <;> omega

theorem Result.empty_after_one {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (large : 16000 ≤ m)
    (low : 0 < count result.final.tag Tag.lowStart) (beforeTrigger : ¬Trigger ε result.final)
    (t : State m) (step : advance ε result.final x = some t) :
    (m : ℝ) / 64 - 1 < tagCount t.tag .empty := by
  have before := result.empty_bins_positive_fraction hε large low beforeTrigger
  have counts : (tagCount result.final.tag .empty : ℝ) ≤ tagCount t.tag .empty + 1 := by
    exact_mod_cast advance_empty_count step
  linarith

theorem Result.eight_empty_after_one {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (large : 16000 ≤ m)
    (low : 0 < count result.final.tag Tag.lowStart) (beforeTrigger : ¬Trigger ε result.final)
    (t : State m) (step : advance ε result.final x = some t) : 8 ≤ tagCount t.tag .empty := by
  have bound := result.empty_after_one hε large low beforeTrigger t step
  have bins : (16000 : ℝ) ≤ m := by exact_mod_cast large
  have enough : (8 : ℝ) ≤ tagCount t.tag .empty := by linarith
  exact_mod_cast enough

end BinStretching.Starting
