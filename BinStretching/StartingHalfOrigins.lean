module

public import BinStretching.StartingFreshTrace

/-! # A half bin with earlier small or quarter items cannot be created in the dense phase -/

@[expose] public section

namespace BinStretching.Starting

theorem CompletionRelabel.half_origin {a b : Tag} (change : CompletionRelabel a b) (half : b.half = true) : a = b := by
  rcases change with same | ⟨rfl, _⟩
  · exact same
  · simp [Tag.half] at half

theorem admitQuarter_half_origin {m : ℕ} (s : State m) (a b : Fin m)
    (half : ((admitQuarter s a).tag b).half = true) : s.tag b = (admitQuarter s a).tag b := by
  unfold admitQuarter at half ⊢
  split_ifs at half ⊢ with guard
  · exact (transfer_relabels s.tag a guard.1 b).half_origin half
  · rfl

theorem normalizeState_half_origin {m : ℕ} (s : State m) (b : Fin m)
    (half : ((normalizeState s).tag b).half = true) : s.tag b = (normalizeState s).tag b :=
  ((normalizeState_run s).relabels b).half_origin half

theorem finishSwap_half_origin {m : ℕ} (ε : ℝ) (s : State m) (a i : Fin m)
    (half : ((finishSwap ε s a).tag i).half = true) : s.tag i = (finishSwap ε s a).tag i := by
  unfold finishSwap at half ⊢
  split_ifs at half ⊢ with available
  · let data : SwapData ε s a (Classical.choose available) := Classical.choice (Classical.choose_spec available)
    change ((swapped data).tag i).half = true at half
    change s.tag i = (swapped data).tag i
    by_cases second : i = Classical.choose available
    · subst i; simp [swapped, Tag.half] at half
    · by_cases first : i = a
      · subst i; simp [swapped, second, Tag.half] at half
      · simp [swapped, first, second]
  · rfl

theorem postprocess_half_origin {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) (b : Fin m)
    (half : ((postprocess ε s choice).tag b).half = true) : s.tag b = (postprocess ε s choice).tag b := by
  unfold postprocess at half ⊢
  split_ifs at half ⊢
  · exact normalizeState_half_origin s b half
  · unfold postprocessNew at half ⊢
    dsimp only at half ⊢
    split_ifs at half ⊢
    · have swapped := finishSwap_half_origin ε _ choice.bin b half
      have beforeSwap : ((normalizeState (admitQuarter s choice.bin)).tag b).half = true := by rw [swapped]; exact half
      have normalized := normalizeState_half_origin _ b beforeSwap
      have beforeNormalize : ((admitQuarter s choice.bin).tag b).half = true := by rw [normalized]; exact beforeSwap
      exact (admitQuarter_half_origin s choice.bin b beforeNormalize).trans (normalized.trans swapped)
    · have normalized := normalizeState_half_origin _ b half
      have beforeNormalize : ((admitQuarter s choice.bin).tag b).half = true := by rw [normalized]; exact half
      exact (admitQuarter_half_origin s choice.bin b beforeNormalize).trans normalized

theorem dispatch_no_loaded_half {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice)
    (noReset : choice.rule.resetsVolume = false) (low : count s.tag Tag.lowStart = 0) :
    choice.target ≠ .halfSmall ∧ choice.target ≠ .halfQuarter := by
  have none := (count_zero s.tag Tag.lowStart).mp low choice.bin
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  obtain ⟨_, eligible, target, rule⟩ := runQuery_spec ε s x query choice selected
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals cases tag : s.tag choice.bin <;> simp_all [Tag.availableComplete, canComplete, completionTarget]
    all_goals split_ifs at target <;> simp_all
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals cases tag : s.tag choice.bin <;> simp_all [Rule.resetsVolume, Tag.lowStart]

theorem advance_loaded_half_origin {m : ℕ} {ε x : ℝ} {s t : State m}
    (hε : Admissible ε) (dense : DenseComplete ε s) (frozen : FrozenInvariant ε s)
    (low : count s.tag Tag.lowStart = 0) (notFirstFit : ¬FirstFitGood ε s)
    (step : advance ε s x = some t) (b : Fin m)
    (loaded : t.tag b = .halfSmall ∨ t.tag b = .halfQuarter) : s.tag b = t.tag b := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    have noReset : choice.rule.resetsVolume = false := Bool.eq_false_iff.mpr (fun reset =>
      notFirstFit (dispatch_reset_simpleFillUp hε frozen dense choice found reset).firstFitGood)
    have half : ((postprocess ε (put s choice.bin x choice.target) choice).tag b).half = true := by
      rcases loaded with tag | tag <;> simp [tag, Tag.half]
    have origin := postprocess_half_origin ε (put s choice.bin x choice.target) choice b half
    have placed := loaded
    rw [← origin] at placed
    by_cases same : b = choice.bin
    · subst b
      simp only [put, Function.update_self] at placed
      exact False.elim (placed.elim (dispatch_no_loaded_half choice found noReset low).1
        (dispatch_no_loaded_half choice found noReset low).2)
    · simpa only [put, Function.update_of_ne same] using origin

theorem FirstFitAvoidingTrace.loaded_half_origin {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (execution : FirstFitAvoidingTrace ε s input t) (hε : Admissible ε)
    (dense : DenseComplete ε s) (frozen : FrozenInvariant ε s) (low : count s.tag Tag.lowStart = 0)
    (b : Fin m) (loaded : t.tag b = .halfSmall ∨ t.tag b = .halfQuarter) : s.tag b = t.tag b := by
  induction execution with
  | nil => rfl
  | cons notFirstFit step later ih =>
    have nextLow := advance_no_low_before_simpleFillUp hε frozen dense low (fun simple => notFirstFit simple.firstFitGood) step
    have next := ih (dense.advance step) (frozen_advance frozen step) nextLow loaded
    have nextLoaded : _ := loaded
    rw [← next] at nextLoaded
    exact (advance_loaded_half_origin hε dense frozen low notFirstFit step b nextLoaded).trans next

end BinStretching.Starting
