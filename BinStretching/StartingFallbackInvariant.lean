module

public import BinStretching.StartingFallbackSearch

/-! # The weaker invariants needed after the first last-resort placement -/

@[expose] public section

namespace BinStretching.Starting.Fallback

def OtherWeight {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ b ∈ s.other, 4 ≤ ((s.raw.virtual b).map (bigWeight ε)).sum

theorem bin_two {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (occupied : Occupied s) (classified : Classified ε s) (noLow : NoLow s) (otherWeight : OtherWeight ε s)
    (b : Fin m) : 2 ≤ ((s.raw.virtual b).map (bigWeight ε)).sum := by
  by_cases other : b ∈ s.other
  · exact (by omega : 2 ≤ 4).trans (otherWeight b other)
  · have content := (classified b other).big_units hε
    have nonempty : s.raw.tag b ≠ .empty := fun empty => other ((occupied b).mpr empty)
    have low := noLow b
    cases tag : s.raw.tag b <;> simp_all [Tag.bigUnits]
    all_goals omega

theorem prescribed_otherWeight {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (occupied : Occupied s) (before : OtherWeight ε s) (found : dispatch ε s x = some choice) :
    OtherWeight ε (prescribed ε s x choice) := by
  intro b member
  have different := (Finset.mem_erase.mp member).1
  have old := (Finset.mem_erase.mp member).2
  have noSwap := (dispatch_routing occupied found).2.2.1
  change 4 ≤ (((postprocess ε (put s.raw choice.bin x choice.target) choice).virtual b).map (bigWeight ε)).sum
  rw [(postprocess_no_swap_data ε _ choice noSwap).1]
  simpa only [put, Function.update_of_ne different] using before b old

theorem fallback_otherWeight {m : ℕ} {ε x : ℝ} {s : State m}
    (before : OtherWeight ε s) (two : ∀ b, 2 ≤ ((s.raw.virtual b).map (bigWeight ε)).sum)
    (incoming : 2 ≤ bigWeight ε x) (selected : Fin m) : OtherWeight ε (fallback ε s x selected) := by
  intro b member
  by_cases same : b = selected
  · subst b
    simp only [fallback, put, Function.update_self, List.map_cons, List.sum_cons]
    have bound := two selected
    omega
  · have old : b ∈ s.other := by
      change b ∈ if fallbackTag ε s x selected = .empty then insert selected s.other else s.other.erase selected at member
      split_ifs at member
      · exact (Finset.mem_insert.mp member).resolve_left same
      · exact (Finset.mem_erase.mp member).2
    simpa only [fallback, put, Function.update_of_ne same] using before b old

theorem advance_charged {m : ℕ} {ε x : ℝ} {s t : State m}
    (occupied : Occupied s) (before : ChargedVolumeInvariant ε s.raw) (nonneg : 0 ≤ x)
    (step : advance ε s x = some t) : ChargedVolumeInvariant ε t.raw := by
  obtain ⟨b, _, _, _, virtual, assigned, _⟩ := advance_data occupied step
  intro a
  rw [virtual, assigned]
  exact put_chargedVolume before nonneg b .empty a

theorem advance_complete_count {m : ℕ} {ε x : ℝ} {s t : State m}
    (occupied : Occupied s) (step : advance ε s x = some t) :
    count s.raw.tag Tag.completeBin ≤ count t.raw.tag Tag.completeBin := by
  rcases advance_cases step with ⟨choice, found, rfl⟩ | ⟨failed, selected, found, rfl⟩
  · apply le_trans ?_ (postprocess_complete_count ε _ choice)
    apply count_mono
    intro b complete
    by_cases same : b = choice.bin
    · subst b
      have target := (dispatch_routing occupied found).2.2.2.2 complete
      simpa only [put, Function.update_self, target.2] using complete
    · simpa only [put, Function.update_of_ne same] using complete
  · apply count_mono
    intro b complete
    have different : b ≠ selected := by
      intro same
      subst b
      have active := (lastResort_safe ε s.raw x selected found).1
      have available : (s.raw.tag selected).availableComplete = true := by
        cases tag : s.raw.tag selected <;> simp_all [Tag.completeBin, Tag.availableComplete]
      have none := dispatch_none_complete occupied failed
      have cannot := (runQuery_none ε s.raw x _).mp none selected
      exact cannot ⟨available, active, (lastResort_safe ε s.raw x selected found).2⟩
    simpa only [fallback, put, Function.update_of_ne different] using complete

theorem dispatch_exceptional_origin {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (occupied : Occupied s) (noLow : NoLow s) (found : dispatch ε s x = some choice) :
    (choice.target.half = true → (s.raw.tag choice.bin).half = true) ∧
      choice.target ≠ .large ∧ choice.target ≠ .niceOne := by
  obtain ⟨query, member, eligible, mask, target, rule⟩ := dispatch_spec found
  have old := noLow choice.bin
  have other := occupied choice.bin
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at eligible target rule mask
    all_goals cases tag : s.raw.tag choice.bin <;> simp_all [Tag.availableComplete, completionTarget, Tag.half]
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at eligible target rule mask
    all_goals cases tag : s.raw.tag choice.bin <;> simp_all [Tag.half]

theorem advance_exceptional_origin {m : ℕ} {ε x : ℝ} {s t : State m}
    (occupied : Occupied s) (noLow : NoLow s) (step : advance ε s x = some t) (b : Fin m) :
    ((t.raw.tag b).half = true → (s.raw.tag b).half = true) ∧
      (t.raw.tag b = .large → s.raw.tag b = .large) ∧ (t.raw.tag b = .niceOne → s.raw.tag b = .niceOne) := by
  rcases advance_cases step with ⟨choice, found, rfl⟩ | ⟨_, selected, _, rfl⟩
  · have origin := dispatch_exceptional_origin occupied noLow found
    have noSwap := (dispatch_routing occupied found).2.2.1
    change (((postprocess ε (put s.raw choice.bin x choice.target) choice).tag b).half = true → (s.raw.tag b).half = true) ∧
        ((postprocess ε (put s.raw choice.bin x choice.target) choice).tag b = .large → s.raw.tag b = .large) ∧
        ((postprocess ε (put s.raw choice.bin x choice.target) choice).tag b = .niceOne → s.raw.tag b = .niceOne)
    rcases postprocess_relabels_no_swap ε (put s.raw choice.bin x choice.target) choice noSwap b with eq | ⟨eq, _⟩
    · rw [← eq]
      by_cases same : b = choice.bin
      · subst b; simpa only [put, Function.update_self] using ⟨origin.1, fun h => False.elim (origin.2.1 h), fun h => False.elim (origin.2.2 h)⟩
      · simp [put, same]
    · simp [eq, Tag.half]
  · by_cases same : b = selected
    · subst b
      simp only [fallback, put, Function.update_self]
      unfold fallbackTag; split_ifs <;> simp [Tag.half]
    · simp [fallback, put, same]

end BinStretching.Starting.Fallback
