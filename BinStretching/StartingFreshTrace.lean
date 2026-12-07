module

public import BinStretching.StartingFreshReserve

/-! # The eight-bin reserve argument along an actual continuation -/

@[expose] public section

namespace BinStretching.Starting

inductive FirstFitAvoidingTrace {m : ℕ} (ε : ℝ) : State m → List ℝ → State m → Prop
  | nil (s : State m) : FirstFitAvoidingTrace ε s [] s
  | cons {s next t : State m} {x : ℝ} {rest : List ℝ}
      (notFirstFit : ¬FirstFitGood ε s)
      (step : advance ε s x = some next) (later : FirstFitAvoidingTrace ε next rest t) :
      FirstFitAvoidingTrace ε s (x :: rest) t

theorem FirstFitAvoidingTrace.trace {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (execution : FirstFitAvoidingTrace ε s input t) : Trace ε s input t := by
  induction execution with
  | nil => exact .nil _
  | cons notFirstFit step later ih => exact .prescribed step ih

theorem FirstFitAvoidingTrace.no_low {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (execution : FirstFitAvoidingTrace ε s input t) (hε : Admissible ε)
    (dense : DenseComplete ε s) (frozen : FrozenInvariant ε s) (low : count s.tag Tag.lowStart = 0) :
    count t.tag Tag.lowStart = 0 := by
  induction execution with
  | nil => exact low
  | cons notFirstFit step later ih =>
    exact ih (dense.advance step) (frozen_advance frozen step)
      (advance_no_low_before_simpleFillUp hε frozen dense low (fun simple => notFirstFit simple.firstFitGood) step)



end BinStretching.Starting
