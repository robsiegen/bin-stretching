module

public import BinStretching.StartingCheckpointConsumption

/-! # The stopping guards determine the checkpoint's consumed prefix and final state -/

@[expose] public section

namespace BinStretching.Starting

theorem UntilGoodTrace.unique_stop {m : ℕ} {ε : ℝ} {s t u : State m}
    {left right leftRest rightRest : List ℝ}
    (first : UntilGoodTrace ε s left t) (second : UntilGoodTrace ε s right u)
    (split : left ++ leftRest = right ++ rightRest)
    (firstDone : leftRest = [] ∨ Trigger ε t ∨ GoodState ε t)
    (secondDone : rightRest = [] ∨ Trigger ε u ∨ GoodState ε u) :
    left = right ∧ leftRest = rightRest ∧ t = u := by
  induction first generalizing right leftRest rightRest u with
  | nil =>
    cases second with
    | nil => exact ⟨rfl, by simpa only [List.nil_append] using split, rfl⟩
    | cons notGood beforeTrigger empty step later =>
      rcases firstDone with done | trigger | good
      · simp [done] at split
      · exact False.elim (beforeTrigger trigger)
      · exact False.elim (notGood good)
  | @cons s next t x rest notGood beforeTrigger empty step later ih =>
    cases second with
    | nil =>
      rcases secondDone with done | trigger | good
      · simp [done] at split
      · exact False.elim (beforeTrigger trigger)
      · exact False.elim (notGood good)
    | @cons _ nextOther _ y other otherNotGood otherTrigger otherEmpty otherStep otherLater =>
      simp only [List.cons_append, List.cons.injEq] at split
      obtain ⟨rfl, tailSplit⟩ := split
      have same : next = nextOther := Option.some.inj (step.symm.trans otherStep)
      subst nextOther
      obtain ⟨tail, remaining, final⟩ := ih otherLater tailSplit firstDone secondDone
      exact ⟨by simp only [tail], remaining, final⟩

theorem Checkpoint.same_execution {m : ℕ} {ε : ℝ} {input : List ℝ}
    (first second : Checkpoint m ε input) :
    first.consumed = second.consumed ∧ first.remaining = second.remaining ∧ first.final = second.final :=
  first.trace.unique_stop second.trace (first.inputSplit.symm.trans second.inputSplit) first.terminal second.terminal

end BinStretching.Starting
