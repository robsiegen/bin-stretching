module

public import BinStretching.StartingCompleteVolumeFacts

/-! # New complete bins have sufficient assigned volume except for small exceptions -/

@[expose] public section

namespace BinStretching.Starting

theorem runQuery_best_selection {m : ℕ} {ε x : ℝ} {s : State m} (query : Query m)
    (best : query.best = true) (choice : Choice m) (found : runQuery ε s x query = some choice) :
    bestAccept s.assigned (accepted ε s x query) (allBins s) = some choice.bin := by
  simp only [runQuery, best, ite_true] at found
  cases chosen : bestAccept s.assigned (accepted ε s x query) (allBins s) with
  | none => simp [chosen] at found
  | some b =>
    simp only [chosen, Option.map_some, Option.some.injEq] at found
    subst choice
    rfl

theorem Ready.lowStart_assigned_upper {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (_hε : Admissible ε) (b : Fin m)
    (low : (s.tag b).lowStart = true) : s.assigned b ≤ 6 - 6 * ε := by
  have content := ready.contents b
  cases tag : s.tag b <;> simp only [tag, Tag.lowStart] at low
  all_goals try contradiction
  all_goals rw [tag] at content
  · exact (ready.upper b (by simp [tag])).trans content.2.2
  · have upper := ready.upper b (by simp [tag])
    have level := content.quarterOne_level
    linarith [level.2, _hε.2]

theorem Ready.bestComplete_empty_volume {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} {kind : ItemKind}
    (ready : Ready ε xs s) (hε : Admissible ε) (used : Used s) (choice : Choice m)
    (found : runQuery ε s x (bestCompleteQuery ε s kind x) = some choice)
    (empty : s.tag choice.bin = .empty) (low : 0 < count s.tag Tag.lowStart) :
    12 + 4 * ε ≤ s.assigned choice.bin + x := by
  classical
  by_contra insufficient
  have zero := ready.empty_assigned choice.bin empty
  have upperX : x < 12 + 4 * ε := by linarith [lt_of_not_ge insufficient]
  have content := ready.contents choice.bin
  rw [empty] at content
  have can := (runQuery_spec ε s x _ choice found).2.1.1
  have weight := can.2.2.1.1
  rw [show s.virtual choice.bin = [] from content] at weight
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at weight
  have dominant := bigWeight_four_lower weight
  obtain ⟨a, member⟩ := Finset.card_pos.mp (show 0 < (selected s.tag Tag.lowStart).card by
    rw [selected_card]; exact low)
  have tagLow : (s.tag a).lowStart = true := by simpa [selected] using member
  have fits : s.assigned a + x ≤ 18 - 2 * ε := by
    have bound := ready.lowStart_assigned_upper hε a tagLow
    linarith
  have complete := dominant_complete hε dominant (s.virtual a)
  have eligible : accepted ε s x (bestCompleteQuery ε s kind x) a := by
    cases tag : s.tag a <;> simp only [tag, Tag.lowStart] at tagLow
    all_goals try contradiction
    all_goals simp [accepted, bestCompleteQuery, canComplete, tag, niceAllowed,
      Tag.completeBin, complete, fits]
  have live : s.tag a ≠ .empty := by intro tag; simp [tag, Tag.lowStart] at tagLow
  have selection := runQuery_best_selection _ rfl choice found
  exact ready.bestAccept_nonempty used _ choice.bin selection a live eligible empty

theorem dispatch_new_complete_volume {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (used : Used s) (bare : BareInvariant s.tag)
    (exactBins : ExactBins s) (smallVolume : SmallVolumeInvariant ε s) (choice : Choice m)
    (found : dispatch ε s x = some choice) (target : choice.target = .complete)
    (old : s.tag choice.bin ≠ .complete) (low : 0 < count s.tag Tag.lowStart)
    (notLow : ¬LowSmall ε s choice.bin) : 12 + 4 * ε ≤ s.assigned choice.bin + x := by
  have query := dispatch_new_complete_query ready hε choice found target old low
  by_cases empty : s.tag choice.bin = .empty
  · exact ready.bestComplete_empty_volume hε used choice query empty low
  have noBare : s.tag choice.bin ≠ .halfBare := by
    intro tag
    have positive := count_positive s.tag (· == Tag.halfBare) choice.bin (by simp [tag])
    rcases bare with none | none
    · change tagCount s.tag .halfBare > 0 at positive
      omega
    · omega
  have spec := runQuery_spec ε s x _ choice query
  exact canComplete_used_volume hε (classify_range ε x) ready.contents exactBins smallVolume choice.bin
    spec.2.1.1 (spec.2.2.1.symm.trans target) spec.2.1.2 empty noBare notLow

end BinStretching.Starting
