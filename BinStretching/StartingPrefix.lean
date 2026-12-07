module

public import BinStretching.StartingQuarterSurvival

/-! # Certified prefixes of the starting-phase execution -/

@[expose] public section

namespace BinStretching.Starting

theorem Trace.append {m : ℕ} {ε : ℝ} {s u t : State m} {xs ys : List ℝ}
    (first : Trace ε s xs u) (second : Trace ε u ys t) : Trace ε s (xs ++ ys) t := by
  induction first with
  | nil => exact second
  | cons beforeTrigger empty step later ih => exact .cons beforeTrigger empty step (ih second)
  | prescribed step later ih => exact .prescribed step (ih second)

def Trace.prefixResult {m : ℕ} {ε : ℝ} {arrived : List ℝ} {s : State m}
    (trace : Trace ε (initial m) arrived s) (hε : Admissible ε)
    (nonneg : ∀ x ∈ arrived, 0 ≤ x) : Result m ε arrived where
  consumed := arrived
  remaining := []
  final := s
  inputSplit := (List.append_nil _).symm
  trace := trace
  history := run_initial_history hε arrived nonneg s trace.run
  terminal := Or.inl rfl

def Result.consumedResult {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) : Result m ε result.consumed where
  consumed := result.consumed
  remaining := []
  final := result.final
  inputSplit := (List.append_nil _).symm
  trace := result.trace
  history := result.history
  terminal := Or.inl rfl

def Result.afterOne {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (beforeTrigger : ¬Trigger ε result.final) (empty : ∃ b, result.final.tag b = .empty)
    (t : State m) (step : advance ε result.final x = some t) : Result m ε (result.consumed ++ [x]) :=
  (result.trace.append (.cons beforeTrigger empty step (.nil t))).prefixResult hε
    (by intro y member; rcases List.mem_append.mp member with old | new
        · exact result.consumed_nonneg y old
        · have eq : y = x := List.mem_singleton.mp new
          simpa only [eq] using nonneg)

/-- Extend an actual prefix by one prescribed placement after selecting a continuation. -/
def Result.afterPrescribed {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (t : State m) (step : advance ε result.final x = some t) : Result m ε (result.consumed ++ [x]) :=
  (result.trace.append (.prescribed step (.nil t))).prefixResult hε
    (by intro y member; rcases List.mem_append.mp member with old | new
        · exact result.consumed_nonneg y old
        · have eq : y = x := List.mem_singleton.mp new
          simpa only [eq] using nonneg)

end BinStretching.Starting
