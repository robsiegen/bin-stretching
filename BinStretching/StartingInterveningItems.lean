module

public import BinStretching.StartingDominantHistory

/-! # Intermediate arrivals inherit feasibility bounds from the final physical packing -/

@[expose] public section

namespace BinStretching.Starting

theorem advance_physical_items {m : ℕ} {ε x : ℝ} {s t : State m}
    (step : advance ε s x = some t) : (Starting.items t.physical).Perm (x :: Starting.items s.physical) := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    rw [postprocess_physical]
    exact items_update_insert s.physical choice.bin x

theorem run_physical_items {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (execution : run ε s input = some t) :
    (Starting.items t.physical).Perm (input ++ Starting.items s.physical) := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; simp
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact (ih execution).trans (((advance_physical_items step).append_left rest).trans List.perm_middle)

theorem Result.intervening_sizes {m : ℕ} {ε : ℝ} {input arrivals : List ℝ} (result : Result m ε input)
    (s : State m) (execution : run ε s arrivals = some result.final) (feasible : ListFeasible m input) :
    ∀ x ∈ arrivals, 0 ≤ x ∧ x ≤ 12 := by
  have permutation := (run_physical_items execution).symm.trans result.items
  intro x member
  have consumed := permutation.mem_iff.mp (List.mem_append_left _ member)
  exact feasible.item_bounds x (by rw [result.inputSplit]; exact List.mem_append_left _ consumed)

end BinStretching.Starting
