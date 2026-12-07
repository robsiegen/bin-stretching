module

public import BinStretching.StartingFallbackWeightBudget

/-! # Best Fit preserves the global weight support when the last nice bin departs -/

@[expose] public section

namespace BinStretching.Starting.Fallback

theorem Core.niceOne_assigned {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (b : Fin m) (nice : s.raw.tag b = .niceOne) :
    5 + ε < s.raw.assigned b ∧ s.raw.assigned b ≤ 6 - 2 * ε := by
  have content := core.known b (by simp [nice])
  rw [nice] at content
  obtain ⟨y, size, eq⟩ := content
  have lower := core.charged b
  have upper := core.ledger.upper b (by simp [nice])
  simp only [eq, List.sum_singleton] at upper
  simp only [eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at lower
  have charged : chargedSize ε y = y := by simp [chargedSize, size.1]
  rw [charged] at lower
  exact ⟨size.1.trans_le lower, upper.trans size.2⟩

theorem Core.large_assigned {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (b : Fin m) (large : s.raw.tag b = .large) :
    6 + 2 * ε < s.raw.assigned b ∧ s.raw.assigned b ≤ 9 - ε := by
  have content := core.known b (by simp [large])
  rw [large] at content
  obtain ⟨y, size, eq⟩ := content
  have lower := core.charged b
  have upper := core.ledger.upper b (by simp [large])
  simp only [eq, List.sum_singleton] at upper
  simp only [eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at lower
  have charged : chargedSize ε y = y := by
    have above : 5 + ε < y := by linarith [size.1, hε.1]
    simp [chargedSize, above]
  rw [charged] at lower
  exact ⟨size.1.trans_le lower, upper.trans size.2⟩

theorem prescribed_nice_count {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (occupied : Occupied s) (noLow : NoLow s) (found : dispatch ε s x = some choice) :
    tagCount (prescribed ε s x choice).raw.tag .niceOne + (if s.raw.tag choice.bin = .niceOne then 1 else 0) =
      tagCount s.raw.tag .niceOne := by
  have target := (dispatch_exceptional_origin occupied noLow found).2.2
  change tagCount (postprocess ε (put s.raw choice.bin x choice.target) choice).tag .niceOne + _ = _
  rw [postprocess_niceOne_count]
  simpa only [tagCount, put, beq_iff_eq, target, ite_false, add_zero] using
    count_update s.raw.tag (· == Tag.niceOne) choice.bin choice.target

theorem fallback_nice_count {m : ℕ} {ε x : ℝ} {s : State m} (b : Fin m) :
    tagCount (fallback ε s x b).raw.tag .niceOne + (if s.raw.tag b = .niceOne then 1 else 0) =
      tagCount s.raw.tag .niceOne := by
  have target : fallbackTag ε s x b ≠ .niceOne := by unfold fallbackTag; split_ifs <;> simp
  simpa only [tagCount, fallback, put, beq_iff_eq, target, ite_false, add_zero] using
    count_update s.raw.tag (· == Tag.niceOne) b (fallbackTag ε s x b)

theorem Core.canComplete_nice_surplus {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m} {kind : ItemKind}
    (core : Core ε past s) (hε : Admissible ε) (size : kind.Range ε x) (b : Fin m)
    (old : s.raw.tag b = .niceOne) (can : canComplete ε s.raw kind x b) :
    6 ≤ ((x :: s.raw.virtual b).map (bigWeight ε)).sum := by
  obtain ⟨allowed, _, complete, _⟩ := can
  have content := core.known b (by simp [old])
  rw [old] at content allowed
  obtain ⟨y, nice, eq⟩ := content
  rcases nice_rule_arrival hε size allowed with below | dominant
  · apply False.elim (complete.not_all_below_middle hε ?_)
    rw [eq]
    intro z member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact below
    · exact nice.2
  · have weight := bigWeight_above_nice nice.1
    simp only [eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bigWeight_dominant hε dominant]
    omega

theorem Core.dispatch_nice_departure {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (choice : Choice m) (found : dispatch ε s x = some choice)
    (old : s.raw.tag choice.bin = .niceOne) :
    tagCount s.raw.tag .niceOne = 2 ∨ 6 ≤ ((x :: s.raw.virtual choice.bin).map (bigWeight ε)).sum := by
  obtain ⟨query, member, eligible, _, target, _⟩ := dispatch_spec found
  rcases List.mem_append.mp member with first | second
  · right
    simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at eligible
    all_goals simp [old, Tag.availableComplete] at eligible
    exact core.canComplete_nice_surplus hε (classify_range ε x) choice.bin old eligible
  · left
    cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals simp_all

theorem Core.fallback_nice_noLarge {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (b : Fin m) (nice : s.raw.tag b = .niceOne)
    (found : lastResort ε s.raw x = some b) (below : x ≤ 9 - ε) : tagCount s.raw.tag .large = 0 := by
  apply (tagCount_zero_iff _ _).mpr
  intro a large
  have niceBound := core.niceOne_assigned b nice
  have largeBound := core.large_assigned hε a large
  have best := fallback_bestFit found a (by simp [large]) (by linarith)
  linarith [hε.1]

theorem Supported.advance {m : ℕ} {ε x : ℝ} {past : List ℝ} {s t : State m}
    (support : Supported ε past s) (core : Core ε past s) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (notFirstFit : ¬FirstFitGood ε s.raw) (step : advance ε s x = some t) : Supported ε (past ++ [x]) t := by
  have after := core.advance hε nonneg notFirstFit step
  rcases support with nice | big | large
  · by_cases remains : 0 < tagCount t.raw.tag .niceOne
    · exact Or.inl remains
    have none : tagCount t.raw.tag .niceOne = 0 := by omega
    rcases advance_cases step with ⟨choice, found, rfl⟩ | ⟨failed, b, found, rfl⟩
    · have counts := prescribed_nice_count core.ledger.occupied core.noLow found
      have old : s.raw.tag choice.bin = .niceOne := by by_contra h; simp [h, none] at counts; omega
      have single : tagCount s.raw.tag .niceOne = 1 := by simp [old, none] at counts; omega
      rcases core.dispatch_nice_departure hε choice found old with pair | surplus
      · omega
      · apply after.supported_of_noNice_surplus hε none choice.bin
        have noSwap := (dispatch_routing core.ledger.occupied found).2.2.1
        simpa only [prescribed, (postprocess_no_swap_data ε _ choice noSwap).1, put, Function.update_self] using surplus
    · have counts := fallback_nice_count (ε := ε) (x := x) (s := s) b
      have old : s.raw.tag b = .niceOne := by by_contra h; simp [h, none] at counts; omega
      by_cases dominant : 9 - ε < x
      · apply after.supported_of_noNice_surplus hε none b
        have oldWeight := core.bin_two hε b
        have incoming : bigWeight ε x = 4 := by simp [bigWeight, bigHalfWeight]; split_ifs <;> linarith [hε.2]
        simp only [fallback, put, Function.update_self, List.map_cons, List.sum_cons, incoming]
        omega
      · have noLarge := core.fallback_nice_noLarge hε b old found (le_of_not_gt dominant)
        have monotone := (advance_exceptional_counts core.ledger.occupied core.noLow step).2.1
        exact after.supported_of_one_deficit hε none (by have half := after.middle.1; omega)
  · right; left
    simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] using
      (show 4 * m ≤ (past.map (bigWeight ε)).sum + bigWeight ε x + 2 by omega)
  · right; right
    simpa only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero] using
      (show 4 * m ≤ (past.map (largeWeight ε)).sum + largeWeight ε x + 2 by omega)

end BinStretching.Starting.Fallback
