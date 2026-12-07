module

public import BinStretching.StartingFallbackClasses

/-! # The complete-bin query keeps its priority after fallback -/

@[expose] public section

namespace BinStretching.Starting.Fallback

theorem maskQuery_nonempty {m : ℕ} {s : State m} (occupied : Occupied s) (query : Query m)
    (nonempty : ∀ b, query.eligible b → s.raw.tag b ≠ .empty) : maskQuery s query = query := by
  have eq : (fun b => query.eligible b ∧ (query.rule = .bestComplete ∨ b ∉ s.other) ∧
      (b ∈ s.other → b ∉ s.quarterOther)) = query.eligible := by
    funext b
    apply propext
    constructor
    · exact And.left
    · intro eligible
      have outside : b ∉ s.other := fun other => nonempty b eligible ((occupied b).mp other)
      exact ⟨eligible, Or.inr outside, fun other => False.elim (outside other)⟩
  cases query
  simp only [maskQuery] at eq ⊢
  rw [eq]

def completeQuery {m : ℕ} (s : State m) : Query m :=
  ⟨.complete, false, fun b => (s.raw.tag b).availableComplete, s.raw.tag⟩

theorem completeQuery_mask {m : ℕ} {s : State m} (occupied : Occupied s) :
    maskQuery s (completeQuery s) = completeQuery s := by
  apply maskQuery_nonempty occupied
  intro b eligible empty
  simp [completeQuery, empty, Tag.availableComplete] at eligible

theorem dispatch_none_complete {m : ℕ} {ε x : ℝ} {s : State m}
    (occupied : Occupied s) (failed : dispatch ε s x = none) : runQuery ε s.raw x (completeQuery s) = none := by
  have none := (runQueries_none ε s.raw x _).mp failed (maskQuery s (completeQuery s))
    (by simp [queries, stepOneQueries, completeQuery])
  simpa only [completeQuery_mask occupied] using none

theorem dispatch_late_complete {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (occupied : Occupied s) (found : dispatch ε s x = some choice)
    (notFirst : choice.rule ≠ .quarterBigPriority) (notSecond : choice.rule ≠ .complete) :
    runQuery ε s.raw x (completeQuery s) = none := by
  unfold dispatch queries at found
  simp only [stepOneQueries, List.cons_append, List.map_cons, runQueries] at found
  cases first : runQuery ε s.raw x (maskQuery s
      ⟨.quarterBigPriority, false, fun b => classify ε x ≠ .small ∧ s.raw.tag b = .quarterBig, fun _ => .quarterOneFive⟩) with
  | some chosen =>
    simp only [first, Option.orElse_some, Option.some.injEq] at found
    subst chosen
    exact False.elim (notFirst (runQuery_spec ε s.raw x _ choice first).2.2.2)
  | none =>
    simp only [first, Option.orElse_none] at found
    change (runQuery ε s.raw x (maskQuery s (completeQuery s))).orElse _ = some choice at found
    rw [completeQuery_mask occupied] at found
    cases second : runQuery ε s.raw x (completeQuery s) with
    | none => rfl
    | some chosen =>
      simp only [second, Option.orElse_some, Option.some.injEq] at found
      subst chosen
      exact False.elim (notSecond (runQuery_spec ε s.raw x _ choice second).2.2.2)

theorem complete_rejection_heavy {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (frozen : FrozenInvariant ε s.raw) (small : x ≤ 5 + ε)
    (failed : runQuery ε s.raw x (completeQuery s) = none) (b : Fin m)
    (complete : (s.raw.tag b).completeBin = true) : 13 - 3 * ε < s.raw.assigned b := by
  by_cases fixed : s.raw.tag b = .frozen
  · have bound := frozen b fixed; linarith [hε.1]
  · have available : (s.raw.tag b).availableComplete = true := by
      cases tag : s.raw.tag b <;> simp_all [Tag.completeBin, Tag.availableComplete]
    have rejects := (runQuery_none ε s.raw x _).mp failed b
    have bound : 18 - 2 * ε < s.raw.assigned b + x := by
      exact lt_of_not_ge (fun fits => rejects ⟨available, fixed, fits⟩)
    linarith

theorem dispatch_none_positive {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (occupied : Occupied s) (frozen : FrozenInvariant ε s.raw)
    (dense : DenseComplete ε s.raw) (notFirstFit : ¬FirstFitGood ε s.raw)
    (failed : dispatch ε s x = none) : 5 + ε < x ∧ 2 ≤ bigWeight ε x := by
  have above : 5 + ε < x := by
    by_contra small
    have simple : SimpleFillUp ε s.raw := ⟨dense, fun b complete =>
      (complete_rejection_heavy hε frozen (le_of_not_gt small) (dispatch_none_complete occupied failed) b complete).le⟩
    exact notFirstFit simple.firstFitGood
  exact ⟨above, bigWeight_above_nice above⟩

theorem dispatch_reset_firstFit {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (hε : Admissible ε) (occupied : Occupied s) (frozen : FrozenInvariant ε s.raw)
    (dense : DenseComplete ε s.raw) (found : dispatch ε s x = some choice)
    (reset : choice.rule.resetsVolume = true) : FirstFitGood ε s.raw := by
  have rejected := dispatch_late_complete occupied found
    (fun eq => by simp [eq, Rule.resetsVolume] at reset) (fun eq => by simp [eq, Rule.resetsVolume] at reset)
  have small : x ≤ 5 + ε := by
    obtain ⟨query, member, eligible, _, target, rule⟩ := dispatch_spec found
    rcases List.mem_append.mp member with first | second
    · simp only [stepOneQueries, List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [rule, Rule.resetsVolume] at reset
    · have range := classify_range ε x
      cases kind : classify ε x <;> simp only [kind, stepTwoQueries] at second
      · rw [kind] at range; exact range.small_upper hε
      · rw [kind] at range; linarith [range.2, hε.1]
      all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at second
      all_goals rcases second with rfl | rfl | rfl
      all_goals simp [rule, Rule.resetsVolume] at reset
  exact (show SimpleFillUp ε s.raw from ⟨dense, fun b complete =>
    (complete_rejection_heavy hε frozen small rejected b complete).le⟩).firstFitGood

end BinStretching.Starting.Fallback
