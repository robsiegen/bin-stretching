module

public import BinStretching.StartingBinWeightHistory

/-! # Assigned volume covers every item with positive big weight -/

@[expose] public section

namespace BinStretching.Starting

noncomputable def chargedSize (ε x : ℝ) : ℝ := if 5 + ε < x then x else 0

def ChargedVolumeInvariant {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ b, ((s.virtual b).map (chargedSize ε)).sum ≤ s.assigned b


theorem chargedSize_le {ε x : ℝ} (nonneg : 0 ≤ x) : chargedSize ε x ≤ x := by
  unfold chargedSize; split_ifs
  · rfl
  · exact nonneg

theorem chargedSize_top_zero {ε x : ℝ} (hε : Admissible ε) (zero : topWeight ε x = 0) : chargedSize ε x = 0 := by
  have low : x ≤ 3 - 3 * ε := by
    by_contra above
    have bound := topWeight_positive (lt_of_not_ge above)
    omega
  have below : ¬5 + ε < x := by linarith [hε.1]
  simp [chargedSize, below]

theorem initial_chargedVolume (ε : ℝ) (m : ℕ) : ChargedVolumeInvariant ε (initial m) := by
  intro b; simp [initial]

theorem put_chargedVolume {m : ℕ} {ε x : ℝ} {s : State m}
    (before : ChargedVolumeInvariant ε s) (nonneg : 0 ≤ x) (b : Fin m) (tag : Tag) :
    ChargedVolumeInvariant ε (put s b x tag) := by
  intro i
  by_cases same : i = b
  · subst i
    simp only [put, Function.update_self, List.map_cons, List.sum_cons]
    have bound := before b
    have size := chargedSize_le (ε := ε) nonneg
    linarith
  · simpa only [put, Function.update_of_ne same] using before i

theorem swapped_chargedVolume {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (before : ChargedVolumeInvariant ε s) (hε : Admissible ε) (data : SwapData ε s a b) :
    ChargedVolumeInvariant ε (swapped data) := by
  have chosen : (data.chosen.map (chargedSize ε)).sum = 0 := by
    apply List.sum_eq_zero
    intro n member
    obtain ⟨x, inside, value⟩ := List.mem_map.mp member
    rw [← value]
    exact chargedSize_top_zero hε (data.zeroWeight x (List.mem_append_left _ inside))
  have rest : (data.rest.map (chargedSize ε)).sum = 0 := by
    apply List.sum_eq_zero
    intro n member
    obtain ⟨x, inside, value⟩ := List.mem_map.mp member
    rw [← value]
    exact chargedSize_top_zero hε (data.zeroWeight x (List.mem_append_right _ inside))
  have quarter : chargedSize ε data.quarter = 0 := by
    have below : ¬5 + ε < data.quarter := by linarith [data.quarterSize.2, hε.1]
    simp [chargedSize, below]
  have big : chargedSize ε data.big = data.big := by
    have above : 5 + ε < data.big := by linarith [data.bigSize.1, hε.2]
    simp [chargedSize, above]
  intro i
  by_cases second : i = b
  · subst i
    have lower := swapped_frozen_volume data
    simp only [swapped, Function.update_self, List.map_cons, List.sum_cons, rest, quarter, big, add_zero] at *
    linarith [data.bigSize.2, hε.2]
  · by_cases first : i = a
    · subst i
      simp only [swapped, Function.update_of_ne second, Function.update_self, chosen]
      linarith [hε.2]
    · simpa only [swapped, Function.update_of_ne first, Function.update_of_ne second] using before i

theorem postprocess_chargedVolume {m : ℕ} {ε : ℝ} {s : State m}
    (before : ChargedVolumeInvariant ε s) (hε : Admissible ε) (choice : Choice m) :
    ChargedVolumeInvariant ε (postprocess ε s choice) := by
  have admitted : ChargedVolumeInvariant ε (admitQuarter s choice.bin) := by
    unfold admitQuarter; split_ifs <;> exact before
  have normalized : ChargedVolumeInvariant ε (normalizeState (admitQuarter s choice.bin)) := admitted
  unfold postprocess
  split_ifs
  · exact before
  · unfold postprocessNew
    dsimp only
    split_ifs
    · unfold finishSwap; split_ifs
      · exact swapped_chargedVolume normalized hε _
      · exact normalized
    · exact normalized

theorem advance_chargedVolume {m : ℕ} {ε x : ℝ} {s t : State m}
    (before : ChargedVolumeInvariant ε s) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (step : advance ε s x = some t) : ChargedVolumeInvariant ε t := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact postprocess_chargedVolume (put_chargedVolume before nonneg choice.bin choice.target) hε choice

theorem run_chargedVolume {m : ℕ} {ε : ℝ} {s t : State m}
    (before : ChargedVolumeInvariant ε s) (hε : Admissible ε) (input : List ℝ)
    (nonneg : ∀ x ∈ input, 0 ≤ x) (execution : run ε s input = some t) : ChargedVolumeInvariant ε t := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact before
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact ih (advance_chargedVolume before hε (nonneg x (by simp)) step)
        (fun y member => nonneg y (List.mem_cons_of_mem _ member)) execution

theorem Result.charged_volume {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) : ChargedVolumeInvariant ε result.final :=
  run_chargedVolume (initial_chargedVolume ε m) hε result.consumed result.consumed_nonneg result.trace.run

end BinStretching.Starting
