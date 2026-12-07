module

public import BinStretching.StartingTransition

/-! # Complete execution for short inputs below the transition threshold

This also supplies a concrete end-to-end check of the starting-phase driver.
The general no-empty-bin theorem needs the paper's good-situation argument;
short inputs instead use the elementary bound on the number of opened bins.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem recordFirstUse_length {m : ℕ} (order : List (Fin m)) (b : Fin m) :
    (recordFirstUse order b).length ≤ order.length + 1 := by
  unfold recordFirstUse
  split_ifs <;> simp

theorem postprocess_order {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) :
    (postprocess ε s choice).order = s.order := by
  classical
  unfold postprocess
  split_ifs with existing
  · rfl
  ·
    unfold postprocessNew
    dsimp only
    split_ifs
    · unfold finishSwap
      split_ifs
      all_goals change (admitQuarter s choice.bin).order = s.order
      all_goals unfold admitQuarter; split_ifs <;> rfl
    · change (admitQuarter s choice.bin).order = s.order
      unfold admitQuarter; split_ifs <;> rfl

theorem advance_order_length {m : ℕ} {ε x : ℝ} {s t : State m} (step : advance ε s x = some t) :
    t.order.length ≤ s.order.length + 1 := by
  unfold advance at step
  cases chosen : dispatch ε s x with
  | none => simp [chosen] at step
  | some choice =>
    simp only [chosen, Option.map_some, Option.some.injEq] at step
    subst t
    rw [postprocess_order]
    exact recordFirstUse_length _ _

theorem run_order_length {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (execution : run ε s input = some t) : t.order.length ≤ s.order.length + input.length := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; simp
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      have before := advance_order_length step
      have after := ih execution
      simp only [List.length_cons]
      omega

theorem Result.opened_bound {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) :
    result.final.order.length ≤ result.consumed.length := by
  simpa only [initial, List.length_nil, zero_add] using run_order_length result.trace.run

theorem Result.empty_of_short {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (short : input.length < m) : ∃ b, result.final.tag b = .empty := by
  classical
  by_contra noEmpty
  have allUsed : result.final.order.toFinset = Finset.univ := by
    ext b
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact (result.history.used b).mpr (fun empty => noEmpty ⟨b, empty⟩)
  have allCount := congrArg Finset.card allUsed
  rw [List.toFinset_card_of_nodup result.history.state.ready.order.1] at allCount
  simp only [Finset.card_univ, Fintype.card_fin] at allCount
  have bound := result.opened_bound
  have lengths := congrArg List.length result.inputSplit
  simp only [List.length_append] at lengths
  omega

theorem Result.complete_or_trigger_of_short {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (short : input.length < m) : result.remaining = [] ∨ Trigger ε result.final := by
  rcases result.terminal with done | trigger | noEmpty
  · exact Or.inl done
  · exact Or.inr trigger
  · exact False.elim (noEmpty (result.empty_of_short short))

theorem Result.counted_le_input {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) (nonneg : ∀ x ∈ input, 0 ≤ x) :
    (∑ b, countedBin ε result.final (quarterExceptionsFor result.final) b) ≤ input.sum := by
  have accounting := accounting_total result.history.state.ready (quarterExceptionsFor result.final)
  have ignored : 0 ≤ ∑ b, ignoredBin ε result.final (quarterExceptionsFor result.final) b :=
    Finset.sum_nonneg (fun b _ => ignoredBin_nonneg result.history.state.ready result.exactBins hε _ b)
  have rest : 0 ≤ result.remaining.sum := List.sum_nonneg (by
    intro x member
    apply nonneg x
    rw [result.inputSplit]
    exact List.mem_append_right _ member)
  have total := congrArg List.sum result.inputSplit
  simp only [List.sum_append] at total
  rw [List.sum_reverse] at accounting
  linarith

theorem Result.complete_of_short {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) (nonneg : ∀ x ∈ input, 0 ≤ x) (short : input.length < m)
    (below : input.sum < (3 + ε) * (m : ℝ) + 100 * (9 - ε)) : result.remaining = [] := by
  rcases result.complete_or_trigger_of_short short with done | trigger
  · exact done
  · have counted := result.counted_le_input hε nonneg
    have positive : 0 ≤ 9 - ε := by linarith [hε.2]
    have completeNonneg : 0 ≤ (count result.final.tag Tag.completeBin : ℝ) := Nat.cast_nonneg _
    have bigNonneg : 0 ≤ (tagCount result.final.tag .quarterBig : ℝ) := Nat.cast_nonneg _
    unfold Trigger at trigger
    nlinarith

end BinStretching.Starting
