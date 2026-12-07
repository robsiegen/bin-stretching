module

public import BinStretching.StartingLastResortFailure

/-! # Big and large weights in each bin never decrease, even under virtual swaps -/

@[expose] public section

namespace BinStretching.Starting

theorem largeWeight_zero_of_top_zero {ε x : ℝ} (hε : Admissible ε) (zero : topWeight ε x = 0) :
    largeWeight ε x = 0 := by
  have low : x ≤ 3 - 3 * ε := by
    by_contra above
    have bound := topWeight_positive (lt_of_not_ge above)
    omega
  have below : x ≤ 6 - 2 * ε := by linarith [hε.1]
  simp [largeWeight, largeHalfWeight, below]

theorem quarter_largeWeight {ε q : ℝ} (hε : Admissible ε) (quarter : ItemKind.quarter.Range ε q) :
    largeWeight ε q = 0 := by
  have below : q ≤ 6 - 2 * ε := by linarith [quarter.2, hε.1]
  simp [largeWeight, largeHalfWeight, below]

theorem swapped_bin_weight {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (data : SwapData ε s a b) (w : ℝ → ℕ)
    (zero : ∀ x, topWeight ε x = 0 → w x = 0) (quarter : w data.quarter = 0) (i : Fin m) :
    (((swapped data).virtual i).map w).sum = ((s.virtual i).map w).sum := by
  have chosen : (data.chosen.map w).sum = 0 := by
    apply List.sum_eq_zero
    intro n member
    obtain ⟨x, inside, value⟩ := List.mem_map.mp member
    rw [← value]
    exact zero x (data.zeroWeight x (List.mem_append_left _ inside))
  have rest : (data.rest.map w).sum = 0 := by
    apply List.sum_eq_zero
    intro n member
    obtain ⟨x, inside, value⟩ := List.mem_map.mp member
    rw [← value]
    exact zero x (data.zeroWeight x (List.mem_append_right _ inside))
  by_cases second : i = b
  · subst i
    rw [(data.secondContents.map w).sum_eq]
    simp [swapped, quarter, chosen, rest]
  · by_cases first : i = a
    · subst i
      simp [swapped, second, data.firstContents, quarter, chosen]
    · simp [swapped, first, second]

theorem postprocess_bin_weight {m : ℕ} {ε : ℝ} (hε : Admissible ε)
    (s : State m) (choice : Choice m) (w : ℝ → ℕ)
    (paper : w = bigWeight ε ∨ w = largeWeight ε) (i : Fin m) :
    (((postprocess ε s choice).virtual i).map w).sum = ((s.virtual i).map w).sum := by
  have swap (t : State m) (a : Fin m) :
      (((finishSwap ε t a).virtual i).map w).sum = ((t.virtual i).map w).sum := by
    unfold finishSwap
    split_ifs with available
    · let data : SwapData ε t a (Classical.choose available) := Classical.choice (Classical.choose_spec available)
      change (((swapped data).virtual i).map w).sum = _
      apply swapped_bin_weight data w
      · intro x zero
        rcases paper with rfl | rfl
        · exact bigWeight_zero_of_top_zero hε zero
        · exact largeWeight_zero_of_top_zero hε zero
      · rcases paper with rfl | rfl
        · exact quarter_bigWeight hε data.quarterSize
        · exact quarter_largeWeight hε data.quarterSize
    · rfl
  have admittedVirtual : ∀ a, (admitQuarter s a).virtual = s.virtual := by
    intro a; unfold admitQuarter; split_ifs <;> rfl
  unfold postprocess
  split_ifs
  · rfl
  · unfold postprocessNew
    split_ifs
    · rw [swap]
      change (((admitQuarter s choice.bin).virtual i).map w).sum = _
      rw [admittedVirtual]
    · change (((admitQuarter s choice.bin).virtual i).map w).sum = _
      rw [admittedVirtual]

theorem advance_bin_weight {m : ℕ} {ε x : ℝ} {s t : State m} (hε : Admissible ε)
    (w : ℝ → ℕ) (paper : w = bigWeight ε ∨ w = largeWeight ε)
    (step : advance ε s x = some t) (b : Fin m) :
    ((s.virtual b).map w).sum ≤ ((t.virtual b).map w).sum := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    rw [postprocess_bin_weight hε _ _ w paper]
    by_cases same : b = choice.bin
    · subst b; simp [put]
    · simp [put, same]

theorem run_bin_weight {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (hε : Admissible ε) (w : ℝ → ℕ) (paper : w = bigWeight ε ∨ w = largeWeight ε)
    (execution : run ε s input = some t) (b : Fin m) :
    ((s.virtual b).map w).sum ≤ ((t.virtual b).map w).sum := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; rfl
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact (advance_bin_weight hε w paper step b).trans (ih execution)

theorem run_no_six_before {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (hε : Admissible ε) (execution : run ε s input = some t)
    (after : ∀ b, ((t.virtual b).map (bigWeight ε)).sum < 6) :
    ∀ b, ((s.virtual b).map (bigWeight ε)).sum < 6 :=
  fun b => (run_bin_weight hε (bigWeight ε) (Or.inl rfl) execution b).trans_lt (after b)

end BinStretching.Starting
