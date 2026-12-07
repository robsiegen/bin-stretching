module

public import BinStretching.StartingFirstFitSubsetPhysical

/-! # A late complete-bin selection certifies the earlier heavy-bin good situation -/

@[expose] public section

namespace BinStretching.Starting

theorem dispatch_complete_query {m : ℕ} {ε x : ℝ} {s : State m}
    (choice : Choice m) (found : dispatch ε s x = some choice) (complete : choice.rule = .complete) :
    runQuery ε s x ⟨.complete, false, fun b => (s.tag b).availableComplete, s.tag⟩ = some choice := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  have rule := (runQuery_spec ε s x query choice selected).2.2.2
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl <;> simp_all

theorem complete_chosen_rejects_before {m : ℕ} {ε x : ℝ} {s : State m}
    (used : Used s) (choice : Choice m) (found : dispatch ε s x = some choice)
    (complete : choice.rule = .complete) (b : Fin m)
    (available : (s.tag b).availableComplete = true)
    (earlier : s.order.idxOf b < s.order.idxOf choice.bin) : 18 - 2 * ε < s.assigned b + x := by
  have selected := dispatch_complete_query choice found complete
  have chosen := (runQuery_spec ε s x _ choice selected).2.1
  have active : s.tag b ≠ .frozen := by intro tag; simp [tag, Tag.availableComplete] at available
  have member : b ∈ s.order := (used b).mpr (by intro tag; simp [tag, Tag.availableComplete] at available)
  have chosenMember : choice.bin ∈ s.order := (used choice.bin).mpr (by
    intro tag; change (s.tag choice.bin).availableComplete = true at chosen; simp [tag, Tag.availableComplete] at chosen)
  have rejected := runQuery_first_reject ε s x _ choice rfl selected b (by
    simpa only [allBins, List.idxOf_append_of_mem member, List.idxOf_append_of_mem chosenMember] using earlier)
  by_contra fits
  exact rejected ⟨available, active, le_of_not_gt fits⟩

theorem Result.firstFitGood_of_late_small {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (small : x ≤ 5 + ε)
    (choice : Choice m) (found : dispatch ε result.final x = some choice) (complete : choice.rule = .complete)
    (heavyBins : Finset (Fin m))
    (threshold : (3 + ε) / (4 - 2 * ε) * (m : ℝ) + 4 ≤ heavyBins.card)
    (members : ∀ b ∈ heavyBins, (result.final.tag b).completeBin = true)
    (earlier : ∀ b ∈ heavyBins, result.final.order.idxOf b < result.final.order.idxOf choice.bin) :
    FirstFitGood ε result.final := by
  refine ⟨heavyBins, threshold, ?_⟩
  intro b member
  by_cases frozen : result.final.tag b = .frozen
  · have lower := result.frozen_volume b frozen
    linarith [hε.1]
  · have available : (result.final.tag b).availableComplete = true := by
      have tag := members b member
      cases eq : result.final.tag b <;> simp_all [Tag.completeBin, Tag.availableComplete]
    have rejected := complete_chosen_rejects_before result.history.used choice found complete b available (earlier b member)
    linarith

theorem advance_order_extension {m : ℕ} {ε x : ℝ} {s t : State m} (step : advance ε s x = some t) :
    ∃ later, t.order = s.order ++ later := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    rw [postprocess_order]
    change ∃ later, recordFirstUse s.order choice.bin = s.order ++ later
    unfold recordFirstUse
    split_ifs
    · exact ⟨[], (List.append_nil _).symm⟩
    · exact ⟨[choice.bin], rfl⟩

theorem run_order_extension {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (execution : run ε s input = some t) : ∃ later, t.order = s.order ++ later := by
  induction input generalizing s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact ⟨[], (List.append_nil _).symm⟩
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      obtain ⟨first, eqFirst⟩ := advance_order_extension step
      obtain ⟨later, eqLater⟩ := ih execution
      exact ⟨first ++ later, by rw [eqLater, eqFirst, List.append_assoc]⟩

theorem run_old_before_new {m : ℕ} {ε : ℝ} {s t : State m} {input : List ℝ}
    (execution : run ε s input = some t) (a b : Fin m) (old : a ∈ s.order) (new : b ∉ s.order) :
    t.order.idxOf a < t.order.idxOf b := by
  obtain ⟨later, order⟩ := run_order_extension execution
  rw [order, List.idxOf_append_of_mem old, List.idxOf_append_of_notMem new]
  have before := List.idxOf_lt_length_of_mem old
  omega

end BinStretching.Starting
