module

public import BinStretching.StartingCheckpointCausality

/-! # Starting traces extend consistently, including at the end of a supplied input

A checkpoint that merely ran out of supplied input can continue when more
arrivals appear. Its existing steps remain the exact initial segment of the
extended execution. A genuine stopping checkpoint instead remains fixed.
-/

@[expose] public section

namespace BinStretching.Starting

theorem UntilGoodTrace.extension_from_complete {m : ℕ} {ε : ℝ} {s t u : State m}
    {xs ys suffix rest : List ℝ}
    (first : UntilGoodTrace ε s xs t) (second : UntilGoodTrace ε s ys u)
    (split : xs ++ suffix = ys ++ rest)
    (terminal : rest = [] ∨ Trigger ε u ∨ GoodState ε u) :
    ∃ later : List ℝ, ys = xs ++ later ∧ UntilGoodTrace ε t later u := by
  induction first generalizing ys rest u with
  | nil => exact ⟨ys, by simp, second⟩
  | @cons s next t x tail notGood beforeTrigger empty step trace ih =>
    cases second with
    | nil =>
      rcases terminal with finished | trigger | good
      · simp [finished] at split
      · exact False.elim (beforeTrigger trigger)
      · exact False.elim (notGood good)
    | @cons _ nextOther _ y other otherNotGood otherTrigger otherEmpty otherStep otherTrace =>
      simp only [List.cons_append, List.cons.injEq] at split
      obtain ⟨rfl, tailSplit⟩ := split
      have same : next = nextOther := Option.some.inj (step.symm.trans otherStep)
      subst nextOther
      obtain ⟨later, after, continuation⟩ := ih otherTrace tailSplit terminal
      exact ⟨later, by simp only [after, List.cons_append], continuation⟩

theorem Checkpoint.finished_extension_trace {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (finished : checkpoint.remaining = [])
    (suffix : List ℝ) (extended : Checkpoint m ε (input ++ suffix)) :
    ∃ later : List ℝ, extended.consumed = checkpoint.consumed ++ later ∧
      UntilGoodTrace ε checkpoint.final later extended.final := by
  have consumed : checkpoint.consumed = input := by
    simpa only [finished, List.append_nil] using checkpoint.inputSplit.symm
  exact checkpoint.trace.extension_from_complete extended.trace
    (by simpa only [consumed] using extended.inputSplit) extended.terminal

theorem Checkpoint.extension_trace {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (suffix : List ℝ)
    (extended : Checkpoint m ε (input ++ suffix)) :
    ∃ later : List ℝ, extended.consumed = checkpoint.consumed ++ later ∧
      UntilGoodTrace ε checkpoint.final later extended.final := by
  by_cases finished : checkpoint.remaining = []
  · exact checkpoint.finished_extension_trace finished suffix extended
  · obtain ⟨consumed, _, final⟩ := checkpoint.unfinished_extension_same suffix finished extended
    refine ⟨[], by simpa only [List.append_nil] using consumed, ?_⟩
    rw [final]
    exact .nil _

theorem startingUntilGood_extension_trace {m : ℕ} {ε : ℝ}
    (hε : Admissible ε) (large : 16000 ≤ m) (input suffix : List ℝ)
    (feasible : ListFeasible m (input ++ suffix)) :
    let checkpoint := startingUntilGood hε large input feasible.prefix
    let extended := startingUntilGood hε large (input ++ suffix) feasible
    ∃ later : List ℝ, extended.consumed = checkpoint.consumed ++ later ∧
      UntilGoodTrace ε checkpoint.final later extended.final :=
  (startingUntilGood hε large input feasible.prefix).extension_trace suffix _

/-- If a completed checkpoint has reached neither stopping condition,
one more feasible arrival is consumed by every checkpoint for that extension.
The physical effect is exactly a legal insertion into the existing bins. -/
theorem Checkpoint.one_item_extension {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (finished : checkpoint.remaining = [])
    (hε : Admissible ε) (x : ℝ) (extended : Checkpoint m ε (input ++ [x]))
    (feasible : ListFeasible m (input ++ [x]))
    (notGood : ¬GoodState ε checkpoint.final) (notTriggered : ¬Trigger ε checkpoint.final) :
    extended.remaining = [] ∧
      PackingRun (fun _ => 18 - 2 * ε) checkpoint.final.physical [x] extended.final.physical := by
  have consumed : checkpoint.consumed = input := by
    simpa only [finished, List.append_nil] using checkpoint.inputSplit.symm
  obtain ⟨later, after, trace⟩ := checkpoint.finished_extension_trace finished [x] extended
  have split : [x] = later ++ extended.remaining := by
    have split := extended.inputSplit
    rw [after, consumed, List.append_assoc] at split
    exact List.append_cancel_left split
  cases later with
  | nil =>
    have same : extended.final = checkpoint.final := by
      have run := trace.trace.run
      exact (by simpa only [Starting.run, Option.some.injEq] using run : checkpoint.final = extended.final).symm
    have waiting : extended.remaining = [x] := by simpa using split.symm
    rcases extended.terminal with done | reached | reached
    · simp [waiting] at done
    · exact False.elim (notTriggered (same ▸ reached))
    · exact False.elim (notGood (same ▸ reached))
  | cons y tail =>
    simp only [List.cons_append, List.cons.injEq] at split
    obtain ⟨rfl, rest⟩ := split
    obtain ⟨rfl, stopped⟩ := List.append_eq_nil_iff.mp rest.symm
    exact ⟨stopped, run_physical checkpoint.history.state.ready hε [x]
      (by simpa using (feasible.item_bounds x (by simp)).1) trace.trace.run⟩

end BinStretching.Starting
