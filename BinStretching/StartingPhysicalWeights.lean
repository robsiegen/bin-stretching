module

public import BinStretching.StartingCheckpointFrozen

/-! # Big and large weights in virtual bins equal the actual physical weights -/

@[expose] public section

namespace BinStretching.Starting

def BinWeightExact {m : ℕ} (w : ℝ → ℕ) (s : State m) : Prop :=
  ∀ b, ((s.physical b).map w).sum = ((s.virtual b).map w).sum

theorem initial_binWeightExact (m : ℕ) (w : ℝ → ℕ) : BinWeightExact w (initial m) := by
  intro b
  rfl

theorem put_binWeightExact {m : ℕ} {w : ℝ → ℕ} {s : State m}
    (before : BinWeightExact w s) (b : Fin m) (x : ℝ) (tag : Tag) : BinWeightExact w (put s b x tag) := by
  intro i
  by_cases same : i = b
  · subst i; simp only [put, Function.update_self, List.map_cons, List.sum_cons]; rw [before b]
  · simpa only [put, Function.update_of_ne same] using before i

theorem postprocess_binWeightExact {m : ℕ} {ε : ℝ} {w : ℝ → ℕ} {s : State m}
    (hε : Admissible ε) (paper : w = bigWeight ε ∨ w = largeWeight ε)
    (before : BinWeightExact w s) (choice : Choice m) : BinWeightExact w (postprocess ε s choice) := by
  intro b
  rw [postprocess_physical, postprocess_bin_weight hε _ _ w paper]
  exact before b

theorem advance_binWeightExact {m : ℕ} {ε x : ℝ} {w : ℝ → ℕ} {s t : State m}
    (hε : Admissible ε) (paper : w = bigWeight ε ∨ w = largeWeight ε)
    (before : BinWeightExact w s) (step : advance ε s x = some t) : BinWeightExact w t := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact postprocess_binWeightExact hε paper (put_binWeightExact before _ _ _) choice

theorem run_binWeightExact {m : ℕ} {ε : ℝ} {w : ℝ → ℕ} {s t : State m} {input : List ℝ}
    (hε : Admissible ε) (paper : w = bigWeight ε ∨ w = largeWeight ε)
    (before : BinWeightExact w s) (execution : run ε s input = some t) : BinWeightExact w t := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact before
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact ih (advance_binWeightExact hε paper before step) execution

theorem Result.physical_bin_weights {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (w : ℝ → ℕ)
    (paper : w = bigWeight ε ∨ w = largeWeight ε) : BinWeightExact w result.final :=
  run_binWeightExact hε paper (initial_binWeightExact m w) result.trace.run



end BinStretching.Starting
