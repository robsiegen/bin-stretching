module

public import BinStretching.StartingPostprocess
public import BinStretching.StartingRoutingFacts

/-! # Finite runs of the starting phase

An unsuccessful prescribed placement returns `none`; it is not silently
replaced by the last-resort packing rule. Successful runs retain a checked
physical packing, the exact multiset of items, and every class certificate.
-/

@[expose] public section

namespace BinStretching.Starting

/-- Handle one starting-phase arrival: select its prescribed bin,
insert it physically, then perform the specified administrative
postprocessing. Postprocessing may change virtual data and labels while
leaving the physical insertion intact. Failure of `dispatch` remains
`none`; there is no silent fallback to a different placement rule here. -/
noncomputable def advance {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) : Option (State m) :=
  (dispatch ε s x).map fun choice => postprocess ε (put s choice.bin x choice.target) choice

theorem advance_ready {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s t : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (nonneg : 0 ≤ x) (step : advance ε s x = some t) : Ready ε (x :: xs) t := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact (before.dispatched hε nonneg choice found).postprocess hε choice

noncomputable def run {m : ℕ} (ε : ℝ) (s : State m) : List ℝ → Option (State m)
  | [] => some s
  | x :: rest => (advance ε s x).bind fun next => run ε next rest

end BinStretching.Starting
