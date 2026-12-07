module

public import BinStretching.StartingHalfOrigins

/-! # Without a six-unit bin, an arriving half item consumes the existing half bin -/

@[expose] public section

namespace BinStretching.Starting

theorem canComplete_half_noSix {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (size : ItemKind.half.Range ε x)
    (b : Fin m) (can : canComplete ε s .half x b) (notLarge : s.tag b ≠ .large)
    (noSix : ((x :: s.virtual b).map (bigWeight ε)).sum < 6) : (s.tag b).half = true := by
  have incomplete := can.2.1
  have allowed := can.1
  have weight := can.2.2.1.1
  have incoming := half_bigWeight hε size
  have content := contents b
  have units := content.big_units hε
  simp only [List.map_cons, List.sum_cons, incoming] at weight noSix
  cases tag : s.tag b <;> simp only [tag, Tag.completeBin, niceAllowed] at incomplete allowed
  all_goals try contradiction
  all_goals try rfl
  all_goals rw [tag] at content units
  · change s.virtual b = [] at content
    simp [content] at weight
  · have zero := smalls_bigWeight hε _ content.2.1
    omega
  · obtain ⟨q, quarter, eq⟩ := content
    simp [eq, quarter_bigWeight hε quarter] at weight
  · obtain ⟨q, r, quarter, other, eq⟩ := content
    simp [eq, quarter_bigWeight hε quarter, quarter_bigWeight hε other] at weight
  · change 4 ≤ ((s.virtual b).map (bigWeight ε)).sum at units
    omega

theorem stepOne_half_consumes {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (size : ItemKind.half.Range ε x)
    (choice : Choice m) (found : runQueries ε s x (stepOneQueries ε s .half x) = some choice)
    (noSix : ((x :: s.virtual choice.bin).map (bigWeight ε)).sum < 6) :
    (s.tag choice.bin).half = true ∧ choice.target.half = false := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s x _ choice found
  obtain ⟨_, eligible, target, _⟩ := runQuery_spec ε s x query choice selected
  have incoming := half_bigWeight hε size
  have units := (contents choice.bin).big_units hε
  simp only [List.map_cons, List.sum_cons, incoming] at noSix
  simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only at eligible target
  · rw [eligible.2] at units
    change 4 ≤ ((s.virtual choice.bin).map (bigWeight ε)).sum at units
    omega
  · have four : 4 ≤ (s.tag choice.bin).bigUnits := by
      cases tag : s.tag choice.bin <;> simp_all [Tag.availableComplete, Tag.bigUnits]
    omega
  · have half := canComplete_half_noSix hε contents size choice.bin eligible.2 (by simp [eligible.1])
      (by simpa only [List.map_cons, List.sum_cons, incoming] using noSix)
    simp [eligible.1, Tag.half] at half
  · have half := canComplete_half_noSix hε contents size choice.bin eligible.2 (by simp [eligible.1])
      (by simpa only [List.map_cons, List.sum_cons, incoming] using noSix)
    simp [eligible.1, Tag.half] at half
  · simp [eligible.1, target, Tag.half]
  · have notLarge : s.tag choice.bin ≠ .large := by simpa using eligible.2
    have half := canComplete_half_noSix hε contents size choice.bin eligible.1 notLarge
      (by simpa only [List.map_cons, List.sum_cons, incoming] using noSix)
    refine ⟨half, ?_⟩
    rw [target]
    rcases Tag.half_cases half with tag | tag | tag <;> simp [tag, completionTarget, Tag.half]

theorem postprocess_half_count {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) :
    count (postprocess ε s choice).tag Tag.half = count s.tag Tag.half := by
  have normal (t : State m) : count (normalizeState t).tag Tag.half = count t.tag Tag.half :=
    (count_congr t.tag (normalizeState t).tag Tag.half (fun b => ((normalizeState_run t).relabels b).middle.1)).symm
  unfold postprocess
  split_ifs
  · exact normal s
  · unfold postprocessNew
    dsimp only
    split_ifs
    · rw [finishSwap_count_preserved ε _ _ Tag.half rfl rfl, normal,
        admitQuarter_count_preserved s choice.bin Tag.half rfl]
    · rw [normal, admitQuarter_count_preserved s choice.bin Tag.half rfl]

theorem advance_half_eliminates {m : ℕ} {ε x : ℝ} {past : List ℝ} {s t : State m}
    (history : HistoryInvariant ε past s) (hε : Admissible ε) (kind : classify ε x = .half)
    (existing : 0 < count s.tag Tag.half) (step : advance ε s x = some t)
    (noSix : ∀ b, ((t.virtual b).map (bigWeight ε)).sum < 6) : count t.tag Tag.half = 0 := by
  have size := classify_range ε x
  rw [kind] at size
  have first : ∃ choice, runQueries ε s x (stepOneQueries ε s .half x) = some choice := by
    cases found : runQueries ε s x (stepOneQueries ε s .half x) with
    | none => have zero := stepOne_no_half history.state.ready hε size found; omega
    | some choice => exact ⟨choice, rfl⟩
  obtain ⟨choice, selected⟩ := first
  have found : dispatch ε s x = some choice := by
    unfold dispatch
    rw [kind, runQueries_append, selected, Option.orElse_some]
  unfold advance at step
  simp only [found, Option.map_some, Option.some.injEq] at step
  subst t
  have bound := noSix choice.bin
  rw [postprocess_bin_weight hε _ _ (bigWeight ε) (Or.inl rfl)] at bound
  simp only [put, Function.update_self] at bound
  have consumed := stepOne_half_consumes hε history.state.ready.contents size choice selected bound
  rw [postprocess_half_count]
  have update := count_update s.tag Tag.half choice.bin choice.target
  simp only [consumed.1, consumed.2, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at update
  have one := history.state.middle.1
  change count (Function.update s.tag choice.bin choice.target) Tag.half = 0
  omega

end BinStretching.Starting
