module

public import BinStretching.StartingFutureContinuation

/-! # The prescribed prefix is an actual physical packing run -/

@[expose] public section

namespace BinStretching.Starting

theorem PackingRun.append {m : ℕ} {capacity : Fin m → ℝ} {a b c : Fin m → List ℝ}
    {xs ys : List ℝ} (first : PackingRun capacity a xs b) (second : PackingRun capacity b ys c) :
    PackingRun capacity a (xs ++ ys) c := by
  induction first with
  | nil => exact second
  | cons bin x nonneg fits later ih => exact .cons bin x nonneg fits (ih second)

theorem advance_physical_run {m : ℕ} {ε x : ℝ} {past : List ℝ} {s t : State m}
    (ready : Ready ε past s) (nonneg : 0 ≤ x)
    (step : advance ε s x = some t) :
    PackingRun (fun _ => 18 - 2 * ε) s.physical [x] t.physical := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    rw [postprocess_physical]
    have safe := dispatch_safe ε s x choice found
    have upper := ready.account.2.2 choice.bin safe.1
    have fits : (s.physical choice.bin).sum + x ≤ 18 - 2 * ε := by
      linarith [safe.2]
    exact .cons choice.bin x nonneg fits (.nil _)

theorem run_physical {m : ℕ} {ε : ℝ} {past : List ℝ} {s t : State m}
    (ready : Ready ε past s) (hε : Admissible ε) (input : List ℝ)
    (nonneg : ∀ x ∈ input, 0 ≤ x) (execution : run ε s input = some t) :
    PackingRun (fun _ => 18 - 2 * ε) s.physical input t.physical := by
  induction input generalizing past s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact .nil _
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      have first := advance_physical_run ready (nonneg x (by simp)) step
      have later := ih (advance_ready ready hε (nonneg x (by simp)) step)
        (fun y member => nonneg y (List.mem_cons_of_mem _ member)) execution
      exact first.append later

theorem Result.physical_execution {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) :
    PackingRun (fun _ => 18 - 2 * ε) (fun _ => []) result.consumed result.final.physical :=
  run_physical (initial_ready hε m) hε result.consumed result.consumed_nonneg result.trace.run

end BinStretching.Starting
