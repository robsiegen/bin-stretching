module

public import BinStretching.StartingBudget

/-! # A certified starting-phase driver

The driver stops after consuming the input, at the counted-volume trigger,
or when no empty bin remains. It checks the trigger before each arrival
and implements every prescribed placement and postprocessing operation.
Excluding the third outcome before a good situation, and choosing the good
situation continuations, remain separate global obligations.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def quarterExceptionsFor {m : ℕ} (s : State m) : Finset (Fin m) :=
  if balanced : (quarterCounts s.tag).Balanced then (quarterRecipients balanced).exceptions else ∅

theorem quarterExceptionsFor_bound {m : ℕ} {s : State m} (balanced : (quarterCounts s.tag).Balanced) :
    (quarterExceptionsFor s).card ≤ 15 := by
  simp only [quarterExceptionsFor, dite_eq_left balanced]
  exact (quarterRecipients balanced).exceptions_bound balanced

noncomputable def Trigger {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  (3 + ε) * (m : ℝ) + ((count s.tag Tag.completeBin : ℝ) + (tagCount s.tag .quarterBig : ℝ) + 100) * (9 - ε) ≤
    ∑ b, countedBin ε s (quarterExceptionsFor s) b

inductive Trace {m : ℕ} (ε : ℝ) : State m → List ℝ → State m → Prop
  | nil (s : State m) : Trace ε s [] s
  | cons {s next t : State m} {x : ℝ} {rest : List ℝ}
      (beforeTrigger : ¬Trigger ε s) (empty : ∃ b, s.tag b = .empty)
      (step : advance ε s x = some next) (later : Trace ε next rest t) : Trace ε s (x :: rest) t
  /-- Prescribed placement during a selected good-situation continuation.
  The stopping conditions belong to the driver, not to this execution certificate. -/
  | prescribed {s next t : State m} {x : ℝ} {rest : List ℝ}
      (step : advance ε s x = some next) (later : Trace ε next rest t) : Trace ε s (x :: rest) t

theorem Trace.run {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ} (trace : Trace ε s input t) :
    Starting.run ε s input = some t := by
  induction trace with
  | nil => rfl
  | cons beforeTrigger empty step later ih => simp only [Starting.run, step, Option.bind_some, ih]
  | prescribed step later ih => simp only [Starting.run, step, Option.bind_some, ih]

/-- Exact bin contents follow from the execution trace, without a separate certificate. -/
theorem Trace.exactBins {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (trace : Trace ε s input t) (before : ExactBins s) : ExactBins t :=
  run_exact before input trace.run

/-- The driver stops before crossing its trigger or using its last empty bin. -/
inductive GuardedTrace {m : ℕ} (ε : ℝ) : State m → List ℝ → State m → Prop
  | nil (s : State m) : GuardedTrace ε s [] s
  | cons {s next t : State m} {x : ℝ} {rest : List ℝ}
      (beforeTrigger : ¬Trigger ε s) (empty : ∃ b, s.tag b = .empty)
      (step : advance ε s x = some next) (later : GuardedTrace ε next rest t) : GuardedTrace ε s (x :: rest) t

theorem GuardedTrace.trace {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (execution : GuardedTrace ε s input t) : Trace ε s input t := by
  induction execution with
  | nil => exact .nil _
  | cons beforeTrigger empty step later ih => exact .cons beforeTrigger empty step ih

theorem finish_from {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m} (history : HistoryInvariant ε past s)
    (exactBins : ExactBins s) (hε : Admissible ε) (input : List ℝ) (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) :
    ∃ consumed remaining t, input = consumed ++ remaining ∧ GuardedTrace ε s consumed t ∧
      HistoryInvariant ε (consumed.reverse ++ past) t ∧ ExactBins t ∧
      (remaining = [] ∨ Trigger ε t ∨ ¬∃ b, t.tag b = .empty) := by
  suffices completed : ∃ consumed remaining t, input = consumed ++ remaining ∧ GuardedTrace ε s consumed t ∧
      HistoryInvariant ε (consumed.reverse ++ past) t ∧
      (remaining = [] ∨ Trigger ε t ∨ ¬∃ b, t.tag b = .empty) by
    obtain ⟨consumed, remaining, t, split, trace, finalHistory, terminal⟩ := completed
    exact ⟨consumed, remaining, t, split, trace, finalHistory, trace.trace.exactBins exactBins, terminal⟩
  clear exactBins
  induction input generalizing past s with
  | nil => exact ⟨[], [], s, rfl, .nil s, history, Or.inl rfl⟩
  | cons x rest ih =>
    by_cases trigger : Trigger ε s
    · exact ⟨[], x :: rest, s, rfl, .nil s, history, Or.inr (Or.inl trigger)⟩
    by_cases empty : ∃ b, s.tag b = .empty
    · have size := sizes x (by simp)
      obtain ⟨next, step, _⟩ := history.state.progress hε size.1 size.2 empty
      have nextHistory := history.advance hε size.1 step
      obtain ⟨consumed, remaining, t, split, trace, finalHistory, terminal⟩ :=
        ih nextHistory (fun y member => sizes y (List.mem_cons_of_mem x member))
      refine ⟨x :: consumed, remaining, t, by simp only [List.cons_append, split], .cons trigger empty step trace, ?_, terminal⟩
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using finalHistory
    · exact ⟨[], x :: rest, s, rfl, .nil s, history, Or.inr (Or.inr empty)⟩

structure Result (m : ℕ) (ε : ℝ) (input : List ℝ) where
  consumed : List ℝ
  remaining : List ℝ
  final : State m
  inputSplit : input = consumed ++ remaining
  trace : Trace ε (initial m) consumed final
  history : HistoryInvariant ε consumed.reverse final
  terminal : remaining = [] ∨ Trigger ε final ∨ ¬∃ b, final.tag b = .empty

/-- The stored trace determines the exact-bin property of the final state. -/
theorem Result.exactBins {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) :
    ExactBins result.final :=
  result.trace.exactBins (initial_exact m)

theorem guarded_result_exists {m : ℕ} {ε : ℝ} (hε : Admissible ε) (input : List ℝ)
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) :
    ∃ result : Result m ε input, GuardedTrace ε (initial m) result.consumed result.final := by
  obtain ⟨consumed, remaining, t, split, trace, history, _, terminal⟩ :=
    finish_from (initial_history hε m) (initial_exact m) hε input sizes
  exact ⟨⟨consumed, remaining, t, split, trace.trace, by simpa only [List.append_nil] using history, terminal⟩, trace⟩

noncomputable def startingPhase {m : ℕ} {ε : ℝ} (hε : Admissible ε) (input : List ℝ)
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) : Result m ε input :=
  Classical.choose (guarded_result_exists hε input sizes)

theorem startingPhase_guarded {m : ℕ} {ε : ℝ} (hε : Admissible ε) (input : List ℝ)
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) :
    GuardedTrace ε (initial m) (startingPhase (m := m) hε input sizes).consumed (startingPhase (m := m) hε input sizes).final :=
  Classical.choose_spec (guarded_result_exists hε input sizes)

theorem Result.capacity {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) :
    ∀ b, (result.final.physical b).sum ≤ 18 - 2 * ε := result.history.state.ready.physical.2.1

theorem Result.items {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) :
    (Starting.items result.final.physical).Perm result.consumed :=
  result.history.state.ready.items.1.trans (List.reverse_perm _)

theorem Result.small_exceptions {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) (hε : Admissible ε) :
    (Finset.univ.filter (LowSmall ε result.final)).card ≤ 2 :=
  lowSmall_card_le_two result.history.state.ready hε result.history.used result.history.smallRejection

theorem Result.middle_exceptions {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) :
    count result.final.tag Tag.exceptional ≤ 4 := exceptional_bound result.history.state.middle result.history.nice

theorem Result.quarterBig_bound {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) :
    tagCount result.final.tag .quarterBig ≤ 15 := by
  apply normalized_big_bound _ result.history.state.balanced result.history.state.normalized
  intro positive
  rcases result.history.priority with none | none
  · omega
  · exact none

noncomputable def Result.credit {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) (hε : Admissible ε) :
    RuleOne.Controller.InitialCredit m :=
  initialCredit result.history.state.ready result.exactBins hε (quarterExceptionsFor result.final)

theorem Result.transition_budget {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) (trigger : Trigger ε result.final) :
    (12 * (m : ℝ) - result.consumed.sum) + (∑ b, (result.credit hε).ignored b) ≤
      (((unusedBins result.final).card : ℝ) - 100 + 4) * (9 - ε) := by
  have budget := initialCredit_budget result.history result.exactBins hε (quarterExceptionsFor result.final) trigger
  simpa only [Result.credit, List.sum_reverse] using budget

end BinStretching.Starting
