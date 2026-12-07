module

public import BinStretching.StartingFallbackContents

/-! # Exact exceptional-bin contents without an exhaustive classification -/

@[expose] public section

namespace BinStretching.Starting.Fallback

def Classified {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ b, b ∉ s.other → Contents ε (s.raw.tag b) (s.raw.virtual b)

def NoLow {m : ℕ} (s : State m) : Prop :=
  ∀ b, s.raw.tag b ≠ .small ∧ s.raw.tag b ≠ .quarterOne ∧ s.raw.tag b ≠ .quarterTwo

theorem dispatch_other_contents {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (occupied : Occupied s) (found : dispatch ε s x = some choice) (other : choice.bin ∈ s.other) :
    Contents ε choice.target (x :: s.raw.virtual choice.bin) := by
  have empty := (occupied choice.bin).mp other
  obtain ⟨query, member, eligible, mask, target, rule⟩ := dispatch_spec found
  have best : query.rule = .bestComplete := mask.resolve_right (fun absent => absent other)
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only at best
    all_goals try contradiction
    dsimp only at eligible target
    simp only [empty, completionTarget] at target
    rw [target]
    exact eligible.1.2.2.1
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals contradiction

theorem dispatch_contents {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (hε : Admissible ε) (nonneg : 0 ≤ x) (occupied : Occupied s) (before : Classified ε s)
    (found : dispatch ε s x = some choice) : Contents ε choice.target (x :: s.raw.virtual choice.bin) := by
  by_cases other : choice.bin ∈ s.other
  · exact dispatch_other_contents occupied found other
  · obtain ⟨query, member, eligible, _, target, _⟩ := dispatch_spec found
    rcases List.mem_append.mp member with first | second
    · exact stepOne_contents_at hε nonneg (classify_range ε x) query first choice (before choice.bin other) eligible target
    · exact stepTwo_contents_at hε (classify_range ε x) query second choice (before choice.bin other) eligible target

theorem prescribed_classified {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (hε : Admissible ε) (nonneg : 0 ≤ x) (occupied : Occupied s) (before : Classified ε s)
    (found : dispatch ε s x = some choice) : Classified ε (prescribed ε s x choice) := by
  have noSwap := (dispatch_routing occupied found).2.2.1
  intro b known
  change Contents ε ((postprocess ε (put s.raw choice.bin x choice.target) choice).tag b)
    ((postprocess ε (put s.raw choice.bin x choice.target) choice).virtual b)
  rw [(postprocess_no_swap_data ε _ choice noSwap).1]
  apply (postprocess_relabels_no_swap ε _ choice noSwap b).contents hε
  by_cases same : b = choice.bin
  · subst b
    simpa only [put, Function.update_self] using dispatch_contents hε nonneg occupied before found
  · have old : b ∉ s.other := fun member => known (Finset.mem_erase.mpr ⟨same, member⟩)
    simpa only [put, Function.update_of_ne same] using before b old

theorem fallback_classified {m : ℕ} {ε x : ℝ} {s : State m}
    (occupied : Occupied s) (before : Classified ε s) (selected : Fin m) :
    Classified ε (fallback ε s x selected) := by
  intro b known
  by_cases same : b = selected
  · subst b
    have unrestricted : ¬quarterRestricted ε s selected := by
      intro restricted
      exact known (by simp [fallback, fallbackTag, restricted])
    by_cases complete : LargeComplete ε (x :: s.raw.virtual selected)
    · simp only [fallback, fallbackTag, unrestricted, ite_false, ite_eq_left complete, put, Function.update_self]
      exact complete
    · by_cases nice : s.raw.tag selected = .niceOne ∧ classify ε x = .nice
      · have old : selected ∉ s.other := by
          intro other
          have empty := (occupied selected).mp other
          rw [nice.1] at empty
          contradiction
        have content := before selected old
        rw [nice.1] at content
        obtain ⟨y, sizeY, eq⟩ := content
        have sizeX := classify_range ε x
        rw [nice.2] at sizeX
        simp only [fallback, put, Function.update_self]
        simp only [fallbackTag, unrestricted, complete, ite_false, nice]
        exact ⟨y, x, sizeY, sizeX, by rw [eq]⟩
      · have member : selected ∈ (fallback ε s x selected).other := by simp [fallback, fallbackTag, unrestricted, complete, nice]
        exact False.elim (known member)
  · have old : b ∉ s.other := by
      intro member
      apply known
      change b ∈ if fallbackTag ε s x selected = .empty then insert selected s.other else s.other.erase selected
      split_ifs
      · exact Finset.mem_insert_of_mem member
      · exact Finset.mem_erase.mpr ⟨same, member⟩
    simpa only [fallback, put, Function.update_of_ne same] using before b old

theorem advance_classified {m : ℕ} {ε x : ℝ} {s t : State m}
    (hε : Admissible ε) (nonneg : 0 ≤ x) (occupied : Occupied s) (before : Classified ε s)
    (step : advance ε s x = some t) : Classified ε t := by
  rcases advance_cases step with ⟨choice, found, rfl⟩ | ⟨_, b, _, rfl⟩
  · exact prescribed_classified hε nonneg occupied before found
  · exact fallback_classified occupied before b

theorem dispatch_noLow_target {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (occupied : Occupied s) (before : NoLow s) (found : dispatch ε s x = some choice) :
    choice.target ≠ .small ∧ choice.target ≠ .quarterOne ∧ choice.target ≠ .quarterTwo := by
  have routing := dispatch_routing occupied found
  obtain ⟨query, member, eligible, mask, target, rule⟩ := dispatch_spec found
  have old := before choice.bin
  have other := occupied choice.bin
  rcases List.mem_append.mp member with first | second
  · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only at eligible target rule mask
    all_goals cases tag : s.raw.tag choice.bin <;> simp_all [Tag.availableComplete, completionTarget]
  · cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
    all_goals try (split_ifs at second)
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
    all_goals rcases second with rfl | rfl | rfl
    all_goals dsimp only at eligible target rule mask
    all_goals cases tag : s.raw.tag choice.bin <;> simp_all

theorem advance_noLow {m : ℕ} {ε x : ℝ} {s t : State m}
    (occupied : Occupied s) (before : NoLow s) (step : advance ε s x = some t) : NoLow t := by
  rcases advance_cases step with ⟨choice, found, rfl⟩ | ⟨_, selected, _, rfl⟩
  · have noSwap := (dispatch_routing occupied found).2.2.1
    have target := dispatch_noLow_target occupied before found
    intro b
    have old : (put s.raw choice.bin x choice.target).tag b ≠ .small ∧
        (put s.raw choice.bin x choice.target).tag b ≠ .quarterOne ∧
        (put s.raw choice.bin x choice.target).tag b ≠ .quarterTwo := by
      by_cases same : b = choice.bin
      · subst b; simpa only [put, Function.update_self] using target
      · simpa only [put, Function.update_of_ne same] using before b
    rcases postprocess_relabels_no_swap ε (put s.raw choice.bin x choice.target) choice noSwap b with eq | ⟨eq, _⟩
    · change (postprocess ε (put s.raw choice.bin x choice.target) choice).tag b ≠ Tag.small ∧
        (postprocess ε (put s.raw choice.bin x choice.target) choice).tag b ≠ Tag.quarterOne ∧
        (postprocess ε (put s.raw choice.bin x choice.target) choice).tag b ≠ Tag.quarterTwo
      rw [← eq]; exact old
    · change (postprocess ε (put s.raw choice.bin x choice.target) choice).tag b ≠ Tag.small ∧
        (postprocess ε (put s.raw choice.bin x choice.target) choice).tag b ≠ Tag.quarterOne ∧
        (postprocess ε (put s.raw choice.bin x choice.target) choice).tag b ≠ Tag.quarterTwo
      simp [eq]
  · intro b
    by_cases same : b = selected
    · subst b
      simp only [fallback, put, Function.update_self]
      unfold fallbackTag; split_ifs <;> simp
    · simpa only [fallback, put, Function.update_of_ne same] using before b

end BinStretching.Starting.Fallback
