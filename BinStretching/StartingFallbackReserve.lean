module

public import BinStretching.StartingFallbackFailure

/-! # The eight-bin reserve remains available throughout fallback -/

@[expose] public section

namespace BinStretching.Starting.Fallback

open scoped BigOperators

def Reserve {m : ℕ} (ε : ℝ) (past : List ℝ) (s : State m) : Prop :=
  ∀ b, (s.raw.tag b = .halfSmall ∨ s.raw.tag b = .halfQuarter) →
    (∀ a, ((s.raw.virtual a).map (bigWeight ε)).sum < 6) →
      4 * m ≤ (past.map (largeWeight ε)).sum + 2

theorem Core.noLow_count {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) : count s.raw.tag Tag.lowStart = 0 := by
  apply (count_zero _ _).mpr
  intro b
  have none := core.noLow b
  cases tag : s.raw.tag b <;> simp_all [Tag.lowStart]

theorem dispatch_no_loaded_half {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (found : dispatch ε s x = some choice) (noReset : choice.rule.resetsVolume = false)
    (low : count s.raw.tag Tag.lowStart = 0) : choice.target ≠ .halfSmall ∧ choice.target ≠ .halfQuarter := by
  have none := (count_zero s.raw.tag Tag.lowStart).mp low choice.bin
  obtain ⟨query, member, eligible, _, target, rule⟩ := dispatch_spec found
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals cases tag : s.raw.tag choice.bin <;> simp_all [Tag.availableComplete, canComplete, completionTarget]
    all_goals split_ifs at target <;> simp_all
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at target eligible rule
    all_goals cases tag : s.raw.tag choice.bin <;> simp_all [Rule.resetsVolume, Tag.lowStart]

theorem Core.advance_loaded_origin {m : ℕ} {ε x : ℝ} {past : List ℝ} {s t : State m}
    (core : Core ε past s) (hε : Admissible ε) (notFirstFit : ¬FirstFitGood ε s.raw)
    (step : Fallback.advance ε s x = some t) (b : Fin m)
    (loaded : t.raw.tag b = .halfSmall ∨ t.raw.tag b = .halfQuarter) : s.raw.tag b = t.raw.tag b := by
  rcases advance_cases step with ⟨choice, found, rfl⟩ | ⟨_, selected, _, rfl⟩
  · have noReset : choice.rule.resetsVolume = false := Bool.eq_false_iff.mpr (fun reset =>
      notFirstFit (dispatch_reset_firstFit hε core.ledger.occupied core.ledger.frozen core.dense found reset))
    have half : (((prescribed ε s x choice).raw.tag b)).half = true := by
      rcases loaded with tag | tag <;> simp [tag, Tag.half]
    have origin := postprocess_half_origin ε (put s.raw choice.bin x choice.target) choice b half
    have placed := loaded
    change (postprocess ε (put s.raw choice.bin x choice.target) choice).tag b = .halfSmall ∨
      (postprocess ε (put s.raw choice.bin x choice.target) choice).tag b = .halfQuarter at placed
    rw [← origin] at placed
    by_cases same : b = choice.bin
    · subst b
      simp only [put, Function.update_self] at placed
      exact False.elim (placed.elim (dispatch_no_loaded_half found noReset core.noLow_count).1
        (dispatch_no_loaded_half found noReset core.noLow_count).2)
    · simpa only [prescribed, put, Function.update_of_ne same] using origin
  · by_cases same : b = selected
    · subst b
      simp only [fallback, put, Function.update_self] at loaded
      unfold fallbackTag at loaded
      split_ifs at loaded <;> simp_all
    · simp [fallback, put, same]

theorem Reserve.advance {m : ℕ} {ε x : ℝ} {past : List ℝ} {s t : State m}
    (reserve : Reserve ε past s) (core : Core ε past s) (hε : Admissible ε)
    (notFirstFit : ¬FirstFitGood ε s.raw) (step : Fallback.advance ε s x = some t) : Reserve ε (past ++ [x]) t := by
  intro b loaded noSix
  have origin := core.advance_loaded_origin hε notFirstFit step b loaded
  have oldLoaded : s.raw.tag b = .halfSmall ∨ s.raw.tag b = .halfQuarter := by rw [origin]; exact loaded
  have oldNoSix : ∀ a, ((s.raw.virtual a).map (bigWeight ε)).sum < 6 := by
    intro a
    exact (advance_bin_weight core.ledger.occupied step (bigWeight ε) a).trans_lt (noSix a)
  have weight := reserve b oldLoaded oldNoSix
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  omega

theorem Reserve.ofResult {m : ℕ} {ε : ℝ} {past input arrivals : List ℝ}
    (before : Result m ε past) (after : Result m ε input) (hε : Admissible ε)
    (good : WeightBased ε before.final) (execution : FirstFitAvoidingTrace ε before.final arrivals after.final)
    (feasible : ListFeasible m input) (empty : ¬∃ b, after.final.tag b = .empty)
    (notSaturated : ¬TopSaturated ε after.final) : Reserve ε after.consumed (ofStarting after.final) := by
  intro b loaded noSix
  exact before.eight_empty_large_weight after hε good execution feasible empty notSaturated noSix b loaded

theorem Core.lastResort_failure_loaded {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (positive : 0 < m) (support : Supported ε past s)
    (feasible : ListFeasible m (past ++ [x])) (failed : lastResort ε s.raw x = none) :
    ∃ b, s.raw.tag b = .halfSmall ∨ s.raw.tag b = .halfQuarter := by
  have size := core.lastResort_failure_not_dominant hε support feasible failed
  have loads := lastResort_failure_load core.ledger.frozen
    (by linarith [hε.1] : 9 - ε ≤ 14 + 2 * ε) (by linarith : (9 - ε) + x ≤ 18 - 2 * ε) failed
  have positiveHalf := core.lastResort_failure_half_exists hε positive support feasible failed
  have someHalf : ∃ b, (s.raw.tag b).half = true := by
    by_contra none
    have zero : count s.raw.tag Tag.half = 0 := by
      apply (count_zero _ _).mpr
      intro b
      exact Bool.eq_false_iff.mpr (fun half => none ⟨b, half⟩)
    omega
  obtain ⟨b, half⟩ := someHalf
  rcases Tag.half_cases half with bare | loaded | loaded
  · have content := core.known b (by simp [bare])
    rw [bare] at content
    obtain ⟨y, halfY, eq⟩ := content
    have upper := core.ledger.upper b (by simp [bare])
    simp only [eq, List.sum_singleton] at upper
    have lower := loads b
    linarith [halfY.2, hε.2]
  · exact ⟨b, Or.inl loaded⟩
  · exact ⟨b, Or.inr loaded⟩

theorem Core.lastResort_exists {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (positive : 0 < m) (support : Supported ε past s)
    (reserve : Reserve ε past s) (feasible : ListFeasible m (past ++ [x])) :
    ∃ b, lastResort ε s.raw x = some b := by
  cases found : lastResort ε s.raw x with
  | some b => exact ⟨b, rfl⟩
  | none =>
    have large := core.lastResort_failure_large hε positive support feasible found
    have noSix := core.lastResort_failure_no_six hε positive support feasible found
    obtain ⟨b, loaded⟩ := core.lastResort_failure_loaded hε positive support feasible found
    have weight := reserve b loaded noSix
    have upper := feasible.paper_weight_bound hε (largeWeight ε) (Or.inr (Or.inr rfl))
    have four := largeWeight_large hε large.1
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, four] at upper
    omega

theorem Core.advance_exists {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (positive : 0 < m) (support : Supported ε past s)
    (reserve : Reserve ε past s) (feasible : ListFeasible m (past ++ [x])) :
    ∃ t, Fallback.advance ε s x = some t := by
  cases found : dispatch ε s x with
  | some choice => exact ⟨prescribed ε s x choice, by simp only [Fallback.advance, found]⟩
  | none =>
    obtain ⟨b, selected⟩ := core.lastResort_exists hε positive support reserve feasible
    exact ⟨fallback ε s x b, by simp only [Fallback.advance, found, selected, Option.map_some]⟩

end BinStretching.Starting.Fallback
