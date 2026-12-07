module

public import BinStretching.StartingLowStartCount

/-! # The historical heavy-bin volume bound holds for every actual run -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem postprocess_heavyVolume {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (exactBins : ExactBins s)
    (before : HeavyVolumeInvariant ε s) (choice : Choice m) :
    HeavyVolumeInvariant ε (postprocess ε s choice) := by
  intro low
  rw [postprocess_lowStart_count] at low
  exact (before low).trans (postprocess_heavyPotential ready hε exactBins choice)

theorem advance_heavyVolume {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s t : State m}
    (history : HistoryInvariant ε xs s) (hε : Admissible ε) (exactBins : ExactBins s)
    (smallVolume : SmallVolumeInvariant ε s) (frozen : FrozenInvariant ε s)
    (before : HeavyVolumeInvariant ε s) (nonneg : 0 ≤ x) (step : advance ε s x = some t) :
    HeavyVolumeInvariant ε t := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact postprocess_heavyVolume (history.state.ready.dispatched hε nonneg choice found) hε
      (dispatch_exact exactBins choice found)
      (dispatch_heavyVolume history hε exactBins smallVolume frozen before nonneg choice found) choice

theorem run_heavyVolume {m : ℕ} {ε : ℝ} {past : List ℝ} {s t : State m}
    (history : HistoryInvariant ε past s) (hε : Admissible ε) (exactBins : ExactBins s)
    (smallVolume : SmallVolumeInvariant ε s) (frozen : FrozenInvariant ε s)
    (before : HeavyVolumeInvariant ε s) (input : List ℝ) (nonneg : ∀ x ∈ input, 0 ≤ x)
    (execution : run ε s input = some t) : HeavyVolumeInvariant ε t := by
  induction input generalizing past s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact before
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      have positive := nonneg x (by simp)
      exact ih (history.advance hε positive step) (advance_exact exactBins step)
        (advance_smallVolume hε smallVolume exactBins positive step) (frozen_advance frozen step)
        (advance_heavyVolume history hε exactBins smallVolume frozen before positive step)
        (fun y member => nonneg y (List.mem_cons_of_mem _ member)) execution

theorem Result.heavy_volume_invariant {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) : HeavyVolumeInvariant ε result.final :=
  run_heavyVolume (initial_history hε m) hε (initial_exact m) (initial_smallVolume ε m)
    (initial_frozen ε m) (initial_heavyVolume ε m) result.consumed result.consumed_nonneg result.trace.run

theorem Result.heavy_assigned_lower {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (low : 0 < count result.final.tag Tag.lowStart) :
    (count result.final.tag Tag.heavyComplete : ℝ) * (12 + 4 * ε) - 2 * (12 + 4 * ε) ≤
      ∑ b, if (result.final.tag b).heavyComplete then result.final.assigned b else 0 :=
  (result.heavy_volume_invariant hε).assigned_lower hε low

end BinStretching.Starting
