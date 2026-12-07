module

public import BinStretching.StartingLateContents

/-! # A dominant item opened late remains alone until a useful switch or surplus -/

@[expose] public section

namespace BinStretching.Starting

theorem FirstFitAvoidingTrace.split {m : ℕ} {ε : ℝ} {s t : State m} (front rest : List ℝ)
    (execution : FirstFitAvoidingTrace ε s (front ++ rest) t) :
    ∃ mid, FirstFitAvoidingTrace ε s front mid ∧ FirstFitAvoidingTrace ε mid rest t := by
  induction front generalizing s with
  | nil => exact ⟨s, .nil s, execution⟩
  | cons x tail ih =>
    cases execution with
    | cons notFirstFit step later =>
      obtain ⟨mid, first, second⟩ := ih later
      exact ⟨mid, .cons notFirstFit step first, second⟩

theorem Result.dominant_opening_singleton {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (size : 9 - ε < x)
    (choice : Choice m) (found : dispatch ε result.final x = some choice)
    (empty : result.final.tag choice.bin = .empty) (t : State m)
    (step : advance ε result.final x = some t) :
    t.tag choice.bin = .complete ∧ t.virtual choice.bin = [x] ∧
      t.physical choice.bin = [x] ∧ t.assigned choice.bin = x := by
  have query := dispatch_dominant_empty_query hε size choice found empty
  have virtual : result.final.virtual choice.bin = [] := by
    have content := result.history.state.ready.contents choice.bin
    simpa only [empty, Contents] using content
  have physical : result.final.physical choice.bin = [] := by
    have perm := (result.exactBins choice.bin (by simp [empty, Tag.exactContents])).1
    rw [virtual] at perm
    exact List.perm_nil.mp perm
  have assigned := result.history.state.ready.empty_assigned choice.bin empty
  unfold advance at step
  simp only [found, Option.map_some, Option.some.injEq] at step
  subst t
  have noSwap : choice.rule ≠ .quarterEmpty := by simp [query.2.2]
  refine ⟨postprocess_complete_tag_no_swap ε _ choice noSwap choice.bin (by simp [put, query.2.1]), ?_, ?_, ?_⟩
  · rw [(postprocess_no_swap_data ε _ choice noSwap).1]
    simp [put, virtual]
  · rw [postprocess_physical]
    simp [put, physical]
  · rw [(postprocess_no_swap_data ε _ choice noSwap).2]
    simp [put, assigned]


end BinStretching.Starting
