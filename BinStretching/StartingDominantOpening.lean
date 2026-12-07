module

public import BinStretching.StartingLatePersistence

/-! # Opening a dominant bin rules out pending nice-item bins -/

@[expose] public section

namespace BinStretching.Starting

theorem classify_dominant {ε x : ℝ} (hε : Admissible ε) (size : 9 - ε < x) :
    classify ε x = .big ∨ classify ε x = .top := by
  have range := classify_range ε x
  cases kind : classify ε x <;> simp only [kind, ItemKind.Range] at range
  · have upper := ItemKind.Range.small_upper hε range; linarith [hε.2]
  · linarith [hε.1]
  · linarith [hε.1]
  · linarith [hε.2]
  · linarith
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem dispatch_dominant_empty_query {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (size : 9 - ε < x) (choice : Choice m)
    (found : dispatch ε s x = some choice) (empty : s.tag choice.bin = .empty) :
    runQuery ε s x (bestCompleteQuery ε s (classify ε x) x) = some choice ∧
      choice.target = .complete ∧ choice.rule = .bestComplete := by
  have noSecond : stepTwoQueries ε s x (classify ε x) = [] := by
    rcases classify_dominant hε size with kind | kind <;> simp [kind, stepTwoQueries]
  unfold dispatch at found
  rw [noSecond, List.append_nil] at found
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  obtain ⟨_, eligible, target, rule⟩ := runQuery_spec ε s x query choice selected
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only at eligible target rule
  all_goals simp [empty, Tag.availableComplete] at eligible target
  exact ⟨selected, by simpa [completionTarget] using target, rule⟩

theorem Ready.dominant_opening_no_niceOne {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (used : Used s)
    (size : 9 - ε < x) (upper : x ≤ 12) (choice : Choice m)
    (found : dispatch ε s x = some choice) (empty : s.tag choice.bin = .empty) :
    tagCount s.tag .niceOne = 0 := by
  apply (tagCount_zero_iff _ _).mpr
  intro a tag
  have query := (dispatch_dominant_empty_query hε size choice found empty).1
  have content := ready.contents a
  rw [tag] at content
  obtain ⟨y, nice, virtual⟩ := content
  have assigned := ready.upper a (by simp [tag])
  simp only [virtual, List.sum_cons, List.sum_nil, add_zero] at assigned
  have fits : s.assigned a + x ≤ 18 - 2 * ε := by linarith [nice.2]
  have complete := dominant_complete hε size (s.virtual a)
  have accepted : accepted ε s x (bestCompleteQuery ε s (classify ε x) x) a := by
    rcases classify_dominant hε size with kind | kind <;>
      simp [Starting.accepted, bestCompleteQuery, canComplete, kind, tag, niceAllowed, Tag.completeBin, complete, fits]
  have best := runQuery_best_selection _ rfl choice query
  exact ready.bestAccept_nonempty used _ choice.bin best a (by simp [tag]) accepted empty

theorem Result.dominant_opening_no_nice {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (size : 9 - ε < x) (upper : x ≤ 12)
    (choice : Choice m) (found : dispatch ε result.final x = some choice)
    (empty : result.final.tag choice.bin = .empty)
    (noSix : ∀ b, ((result.final.virtual b).map (bigWeight ε)).sum < 6) :
    tagCount result.final.tag .niceOne = 0 ∧ tagCount result.final.tag .niceTwo = 0 ∧ tagCount result.final.tag .niceThree = 0 := by
  have noOne := result.history.state.ready.dominant_opening_no_niceOne hε result.history.used size upper choice found empty
  refine ⟨noOne, ?_, ?_⟩
  · rcases result.nice_weight_support hε with one | ⟨b, six⟩ | zero
    · omega
    · exact False.elim (not_le_of_gt (noSix b) six)
    · exact zero
  · apply (tagCount_zero_iff _ _).mpr
    intro b triple
    have bound := (result.history.state.ready.contents b).big_units hε
    rw [triple] at bound
    change 6 ≤ ((result.final.virtual b).map (bigWeight ε)).sum at bound
    exact not_le_of_gt (noSix b) bound

end BinStretching.Starting
