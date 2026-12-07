module

public import BinStretching.OnlineFeasibleStrategy
public import BinStretching.StartingPhysicalPrefix

/-! # Physical continuations after an observed prefix

A single state function describes the bins after each observed continuation.
Its step certificate inserts the current item without moving earlier items.
This contract is shared by continuations after a prefix and evolution from
empty bins; it does not depend on the machine used to produce those states.
-/

@[expose] public section

namespace BinStretching.OnlinePacking

open Starting

/-- One physical state for every observed continuation after the fixed
prefix `past`. The SAME state function must support every next arrival for
which `past ++ observed ++ [x]` satisfies the offline promise. Its `step`
proof is exactly one irreversible physical insertion. Histories violating
the offline promise need no packing guarantee. The unseen continuation is
not supplied to the state function or the next-step rule. -/
structure CausalContinuation (m : ℕ) (capacity : ℝ) (past : List ℝ) where
  state : List ℝ → Fin m → List ℝ
  step : ∀ observed x, ListFeasible m (past ++ (observed ++ [x])) →
    PackingRun (fun _ => capacity) (state observed) [x] (state (observed ++ [x]))

theorem CausalContinuation.append {m : ℕ} {capacity : ℝ} {past : List ℝ}
    (continuation : CausalContinuation m capacity past) (observed suffix : List ℝ)
    (feasible : ListFeasible m (past ++ (observed ++ suffix))) :
    PackingRun (fun _ => capacity) (continuation.state observed) suffix
      (continuation.state (observed ++ suffix)) := by
  induction suffix using List.reverseRecOn with
  | nil => simpa only [List.append_nil] using PackingRun.nil (continuation.state observed)
  | append_singleton suffix x ih =>
    have earlier : ListFeasible m (past ++ (observed ++ suffix)) := by
      apply ListFeasible.prefix (rest := [x])
      simpa only [List.append_assoc] using feasible
    have last := continuation.step (observed ++ suffix) x (by simpa only [List.append_assoc] using feasible)
    simpa only [List.append_assoc] using (ih earlier).append last

end BinStretching.OnlinePacking
