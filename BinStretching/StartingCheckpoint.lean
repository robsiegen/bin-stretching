module

public import BinStretching.StartingDenseSafety

/-! # The starting phase reaches an explicit good situation or the fill-up transition -/

@[expose] public section

namespace BinStretching.Starting

inductive UntilGoodTrace {m : ℕ} (ε : ℝ) : State m → List ℝ → State m → Prop
  | nil (s : State m) : UntilGoodTrace ε s [] s
  | cons {s next t : State m} {x : ℝ} {rest : List ℝ}
      (notGood : ¬GoodState ε s) (beforeTrigger : ¬Trigger ε s) (empty : ∃ b, s.tag b = .empty)
      (step : advance ε s x = some next) (later : UntilGoodTrace ε next rest t) :
      UntilGoodTrace ε s (x :: rest) t

theorem UntilGoodTrace.trace {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (execution : UntilGoodTrace ε s input t) : Trace ε s input t := by
  induction execution with
  | nil => exact .nil _
  | cons notGood beforeTrigger empty step later ih => exact .cons beforeTrigger empty step ih

theorem finish_until_good {m : ℕ} {ε : ℝ} (hε : Admissible ε) (large : 16000 ≤ m)
    {past : List ℝ} (result : Result m ε past) (input : List ℝ)
    (feasible : ListFeasible m (result.consumed ++ input))
    (safe : GoodState ε result.final ∨ DenseQuarterInvariant ε result.final) :
    ∃ consumed remaining t, input = consumed ++ remaining ∧ UntilGoodTrace ε result.final consumed t ∧
      (remaining = [] ∨ Trigger ε t ∨ GoodState ε t) := by
  classical
  induction input generalizing past result with
  | nil => exact ⟨[], [], result.final, rfl, .nil _, Or.inl rfl⟩
  | cons x rest ih =>
    by_cases good : GoodState ε result.final
    · exact ⟨[], x :: rest, result.final, rfl, .nil _, Or.inr (Or.inr good)⟩
    by_cases trigger : Trigger ε result.final
    · exact ⟨[], x :: rest, result.final, rfl, .nil _, Or.inr (Or.inl trigger)⟩
    have invariant : DenseQuarterInvariant ε result.final := safe.resolve_left good
    have empty := result.consumedResult.empty_before_good hε feasible.prefix large invariant trigger good
    have size := feasible.item_bounds x (List.mem_append_right _ (by simp))
    obtain ⟨next, step, _⟩ := result.history.state.progress hε size.1 size.2 empty
    let after := result.afterOne hε size.1 trigger empty next step
    have nextFeasible : ListFeasible m (after.consumed ++ rest) := by
      change ListFeasible m ((result.consumed ++ [x]) ++ rest)
      simpa only [List.append_assoc, List.singleton_append] using feasible
    have nextSafe : GoodState ε next ∨ DenseQuarterInvariant ε next := by
      by_cases goodNext : GoodState ε next
      · exact Or.inl goodNext
      · right
        exact result.denseQuarter_advance hε size.1 large invariant trigger empty
          (fun simple => good (Or.inl simple)) next step nextFeasible.prefix
          (fun weight => goodNext (Or.inr (Or.inl weight)))
    obtain ⟨consumed, remaining, t, split, trace, terminal⟩ := ih after nextFeasible nextSafe
    exact ⟨x :: consumed, remaining, t, by simp only [List.cons_append, split],
      .cons good trigger empty step trace, terminal⟩

structure Checkpoint (m : ℕ) (ε : ℝ) (input : List ℝ) where
  consumed : List ℝ
  remaining : List ℝ
  final : State m
  inputSplit : input = consumed ++ remaining
  trace : UntilGoodTrace ε (initial m) consumed final
  history : HistoryInvariant ε consumed.reverse final
  terminal : remaining = [] ∨ Trigger ε final ∨ GoodState ε final

/-- The stronger stopping trace supplies the same exact-bin fact as an ordinary trace. -/
theorem Checkpoint.exactBins {m : ℕ} {ε : ℝ} {input : List ℝ} (checkpoint : Checkpoint m ε input) :
    ExactBins checkpoint.final :=
  checkpoint.trace.trace.exactBins (initial_exact m)

theorem checkpoint_exists {m : ℕ} {ε : ℝ} (hε : Admissible ε) (large : 16000 ≤ m)
    (input : List ℝ) (feasible : ListFeasible m input) : Nonempty (Checkpoint m ε input) := by
  let start := (Trace.nil (initial m) : Trace ε (initial m) [] (initial m)).prefixResult hε (by simp)
  obtain ⟨consumed, remaining, t, split, trace, terminal⟩ :=
    finish_until_good hε large start input feasible (Or.inr (initial_denseQuarter hε))
  have nonneg : ∀ x ∈ consumed, 0 ≤ x := by
    intro x member
    apply (feasible.item_bounds x _).1
    rw [split]
    exact List.mem_append_left _ member
  exact ⟨⟨consumed, remaining, t, split, trace,
    run_initial_history hε consumed nonneg t trace.trace.run,
    terminal⟩⟩

noncomputable def startingUntilGood {m : ℕ} {ε : ℝ} (hε : Admissible ε) (large : 16000 ≤ m)
    (input : List ℝ) (feasible : ListFeasible m input) : Checkpoint m ε input :=
  Classical.choice (checkpoint_exists hε large input feasible)

def Checkpoint.prefixResult {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) : Result m ε checkpoint.consumed where
  consumed := checkpoint.consumed
  remaining := []
  final := checkpoint.final
  inputSplit := (List.append_nil _).symm
  trace := checkpoint.trace.trace
  history := checkpoint.history
  terminal := Or.inl rfl

theorem Checkpoint.capacity {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) : ∀ b, (checkpoint.final.physical b).sum ≤ 18 - 2 * ε :=
  checkpoint.prefixResult.capacity

theorem Checkpoint.items {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) : (Starting.items checkpoint.final.physical).Perm checkpoint.consumed :=
  checkpoint.prefixResult.items

end BinStretching.Starting
