module

public import BinStretching.StartingFallbackExecution

/-! # The occupied fallback representation and its prescribed routing -/

@[expose] public section

namespace BinStretching.Starting

theorem postprocess_relabels_no_swap {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m)
    (noSwap : choice.rule ≠ .quarterEmpty) (b : Fin m) :
    CompletionRelabel (s.tag b) ((postprocess ε s choice).tag b) := by
  have admitted : CompletionRelabel (s.tag b) ((admitQuarter s choice.bin).tag b) := by
    unfold admitQuarter
    split_ifs with guard
    · exact transfer_relabels s.tag choice.bin guard.1 b
    · exact Or.inl rfl
  unfold postprocess
  split_ifs
  · exact (normalizeState_run s).relabels b
  · simp only [postprocessNew, noSwap, ite_false]
    exact admitted.trans ((normalizeState_run _).relabels b)

theorem CompletionRelabel.empty_iff {a b : Tag} (change : CompletionRelabel a b) : b = .empty ↔ a = .empty := by
  rcases change with rfl | ⟨rfl, rfl | rfl | rfl⟩ <;> simp

theorem CompletionRelabel.frozen_iff {a b : Tag} (change : CompletionRelabel a b) : b = .frozen ↔ a = .frozen := by
  rcases change with rfl | ⟨rfl, rfl | rfl | rfl⟩ <;> simp

namespace Fallback

def Occupied {m : ℕ} (s : State m) : Prop := ∀ b, b ∈ s.other ↔ s.raw.tag b = .empty

theorem ofStarting_occupied {m : ℕ} {s : Starting.State m} (none : ¬∃ b, s.tag b = .empty) :
    Occupied (ofStarting s) := by
  intro b
  have absent : s.tag b ≠ .empty := fun empty => none ⟨b, empty⟩
  simp [ofStarting, absent]

theorem dispatch_routing {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (occupied : Occupied s) (found : dispatch ε s x = some choice) :
    choice.target ≠ .empty ∧ choice.target ≠ .frozen ∧ choice.rule ≠ .quarterEmpty ∧
      (choice.bin ∈ s.other → choice.target = .complete) ∧
      ((s.raw.tag choice.bin).completeBin = true → choice.rule = .complete ∧ choice.target = s.raw.tag choice.bin) := by
  obtain ⟨query, member, eligible, mask, target, rule⟩ := dispatch_spec found
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at target eligible rule mask
    all_goals have other := occupied choice.bin
    all_goals cases tag : s.raw.tag choice.bin <;>
      simp_all [Tag.availableComplete, Tag.completeBin, canComplete, completionTarget]
    all_goals split_ifs <;> simp_all
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at target eligible rule mask
    all_goals have other := occupied choice.bin
    all_goals cases tag : s.raw.tag choice.bin <;> simp_all [Tag.completeBin]

theorem prescribed_occupied {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (occupied : Occupied s) (found : dispatch ε s x = some choice) : Occupied (prescribed ε s x choice) := by
  have routing := dispatch_routing occupied found
  intro b
  change b ∈ s.other.erase choice.bin ↔ (postprocess ε (put s.raw choice.bin x choice.target) choice).tag b = .empty
  rw [(postprocess_relabels_no_swap ε _ choice routing.2.2.1 b).empty_iff]
  by_cases same : b = choice.bin
  · subst b; simp [put, routing.1]
  · simp [put, same, occupied b]

theorem fallback_occupied {m : ℕ} (ε : ℝ) {s : State m} (occupied : Occupied s) (x : ℝ) (selected : Fin m) :
    Occupied (fallback ε s x selected) := by
  intro b
  change b ∈ (if fallbackTag ε s x selected = .empty then insert selected s.other else s.other.erase selected) ↔
    Function.update s.raw.tag selected (fallbackTag ε s x selected) b = .empty
  by_cases same : b = selected
  · subst b; simp only [Function.update_self]; split_ifs <;> simp_all
  · rw [Function.update_of_ne same]
    split_ifs <;> simp [same, occupied b]

theorem advance_occupied {m : ℕ} {ε x : ℝ} {s t : State m}
    (occupied : Occupied s) (step : advance ε s x = some t) : Occupied t := by
  rcases advance_cases step with ⟨choice, found, rfl⟩ | ⟨_, b, _, rfl⟩
  · exact prescribed_occupied occupied found
  · exact fallback_occupied ε occupied x b

theorem fallbackTag_not_frozen {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (b : Fin m) : fallbackTag ε s x b ≠ .frozen := by
  unfold fallbackTag; split_ifs <;> decide

theorem advance_data {m : ℕ} {ε x : ℝ} {s t : State m}
    (occupied : Occupied s) (step : advance ε s x = some t) :
    ∃ b, s.raw.tag b ≠ .frozen ∧ s.raw.assigned b + x ≤ 18 - 2 * ε ∧
      t.raw.physical = Function.update s.raw.physical b (x :: s.raw.physical b) ∧
      t.raw.virtual = Function.update s.raw.virtual b (x :: s.raw.virtual b) ∧
      t.raw.assigned = Function.update s.raw.assigned b (s.raw.assigned b + x) ∧
      (∀ a, t.raw.tag a = .frozen ↔ s.raw.tag a = .frozen) := by
  rcases advance_cases step with ⟨choice, found, rfl⟩ | ⟨_, b, found, rfl⟩
  · have routing := dispatch_routing occupied found
    have safe := dispatch_safe found
    have data := postprocess_no_swap_data ε (put s.raw choice.bin x choice.target) choice routing.2.2.1
    refine ⟨choice.bin, safe.1, safe.2, postprocess_physical _ _ _, data.1, data.2, ?_⟩
    intro a
    change (postprocess ε (put s.raw choice.bin x choice.target) choice).tag a = .frozen ↔ _
    rw [(postprocess_relabels_no_swap ε _ choice routing.2.2.1 a).frozen_iff]
    by_cases same : a = choice.bin
    · subst a; simp [put, routing.2.1, safe.1]
    · simp [put, same]
  · have safe := lastResort_safe ε s.raw x b found
    refine ⟨b, safe.1, safe.2, rfl, rfl, rfl, ?_⟩
    intro a
    by_cases same : a = b
    · subst a; simp [fallback, put, fallbackTag_not_frozen, safe.1]
    · simp [fallback, put, same]

end Fallback
end BinStretching.Starting
