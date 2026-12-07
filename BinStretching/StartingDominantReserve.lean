module

public import BinStretching.StartingCheckpointShort

/-! # The reserve forces a dominant item into a previously empty bin -/

@[expose] public section

namespace BinStretching.Starting

def DominantOpening {m : ℕ} (ε : ℝ) (s : State m) (input : List ℝ) (b : Fin m) : Prop :=
  ∃ front x rest mid choice, input = front ++ x :: rest ∧ run ε s front = some mid ∧
    dispatch ε mid x = some choice ∧ choice.bin = b ∧ mid.tag b = .empty ∧ 9 - ε < x

theorem DominantOpening.prepend {m : ℕ} {ε x : ℝ} {s next : State m} {rest : List ℝ} {b : Fin m}
    (step : advance ε s x = some next) (opening : DominantOpening ε next rest b) :
    DominantOpening ε s (x :: rest) b := by
  obtain ⟨front, y, later, mid, choice, split, execution, found, selected, empty, size⟩ := opening
  refine ⟨x :: front, y, later, mid, choice, ?_, ?_, found, selected, empty, size⟩
  · simp only [List.cons_append, split]
  · simp only [run, step, Option.bind_some, execution]

theorem advance_fresh_or_dominant {m : ℕ} {ε x : ℝ} {past : List ℝ} {s t : State m}
    (history : HistoryInvariant ε past s) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (dense : DenseComplete ε s) (frozen : FrozenInvariant ε s) (notFirstFit : ¬FirstFitGood ε s)
    (notHalf : classify ε x ≠ .half) (noSix : ∀ b, ((t.virtual b).map (bigWeight ε)).sum < 6)
    (step : advance ε s x = some t) (b : Fin m) (old : FreshBin ε s b) :
    FreshBin ε t b ∨ ∃ choice, dispatch ε s x = some choice ∧ choice.bin = b ∧ s.tag b = .empty ∧ 9 - ε < x := by
  classical
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    have noReset : choice.rule.resetsVolume = false := Bool.eq_false_iff.mpr (fun reset =>
      notFirstFit (dispatch_reset_simpleFillUp hε frozen dense choice found reset).firstFitGood)
    have placedNoSix : ∀ i, (((put s choice.bin x choice.target).virtual i).map (bigWeight ε)).sum < 6 := by
      intro i
      have bound := noSix i
      rw [postprocess_bin_weight hε _ _ (bigWeight ε) (Or.inl rfl)] at bound
      exact bound
    by_cases same : b = choice.bin
    · by_cases opening : s.tag b = .empty ∧ 9 - ε < x
      · exact Or.inr ⟨choice, rfl, same.symm, opening⟩
      · left
        have notDominant : x ≤ 9 - ε := by
          by_contra above
          have dominant : 9 - ε < x := lt_of_not_ge above
          have notEmpty : s.tag b ≠ .empty := fun empty => opening ⟨empty, dominant⟩
          have units := (history.state.ready.contents b).big_units hε
          have lower : 2 ≤ (s.tag b).bigUnits := by
            have shape := old.1
            cases tag : s.tag b <;> simp_all [Tag.fresh, Tag.completeBin, Tag.bigUnits]
          have incoming := bigWeight_dominant hε dominant
          have bound := placedNoSix b
          simp only [same, put, Function.update_self, List.map_cons, List.sum_cons, incoming] at bound
          rw [same] at units lower
          omega
        exact postprocess_freshBin hε choice b (dispatch_freshBin hε history.state.ready.contents nonneg choice found
          noReset notHalf notDominant placedNoSix b old)
    · left
      apply postprocess_freshBin hε choice b
      simpa only [FreshBin, put, Function.update_of_ne same] using old

theorem FirstFitAvoidingTrace.fresh_or_dominant {m : ℕ} {ε : ℝ} {s t : State m} {input past : List ℝ}
    (execution : FirstFitAvoidingTrace ε s input t) (history : HistoryInvariant ε past s)
    (hε : Admissible ε) (nonneg : ∀ x ∈ input, 0 ≤ x)
    (dense : DenseComplete ε s) (frozen : FrozenInvariant ε s)
    (noHalf : ∀ x ∈ input, classify ε x ≠ .half)
    (noSix : ∀ b, ((t.virtual b).map (bigWeight ε)).sum < 6)
    (b : Fin m) (old : FreshBin ε s b) : FreshBin ε t b ∨ DominantOpening ε s input b := by
  induction execution generalizing past with
  | nil => exact Or.inl old
  | @cons s next t x rest notFirstFit step later ih =>
    have nextNoSix := run_no_six_before hε later.trace.run noSix
    rcases advance_fresh_or_dominant history hε (nonneg x (by simp)) dense frozen notFirstFit
      (noHalf x (by simp)) nextNoSix step b old with fresh | ⟨choice, found, selected, emptyBin, size⟩
    · rcases ih (history.advance hε (nonneg x (by simp)) step)
        (fun y member => nonneg y (List.mem_cons_of_mem _ member)) (dense.advance step) (frozen_advance frozen step)
        (fun y member => noHalf y (List.mem_cons_of_mem _ member)) noSix fresh with final | opening
      · exact Or.inl final
      · exact Or.inr (opening.prepend step)
    · exact Or.inr ⟨[], x, rest, s, choice, rfl, rfl, found, selected, emptyBin, size⟩

theorem Result.eight_empty_force_new_dominant {m : ℕ} {ε : ℝ} {past input arrivals : List ℝ}
    (before : Result m ε past) (after : Result m ε input) (hε : Admissible ε)
    (good : WeightBased ε before.final) (execution : FirstFitAvoidingTrace ε before.final arrivals after.final)
    (nonneg : ∀ x ∈ arrivals, 0 ≤ x) (feasible : ListFeasible m input)
    (empty : ¬∃ b, after.final.tag b = .empty) (notSaturated : ¬TopSaturated ε after.final)
    (noSix : ∀ b, ((after.final.virtual b).map (bigWeight ε)).sum < 6)
    (b : Fin m) (loaded : after.final.tag b = .halfSmall ∨ after.final.tag b = .halfQuarter) :
    ∃ i, before.final.tag i = .empty ∧ DominantOpening ε before.final arrivals i := by
  classical
  have noHalf := execution.no_half_with_loaded before.history hε nonneg good.1 before.frozen_volume good.2.1 noSix b loaded
  by_contra absent
  let bins := selected before.final.tag (· == Tag.empty)
  have many : 8 ≤ bins.card := by simpa only [bins, selected_card, tagCount] using good.2.2
  have fresh : ∀ i ∈ bins, FreshBin ε after.final i := by
    intro i member
    have oldEmpty : before.final.tag i = .empty := by simpa [bins, selected] using member
    have oldFresh : FreshBin ε before.final i := by simp [FreshBin, oldEmpty, Tag.fresh, Tag.completeBin]
    rcases execution.fresh_or_dominant before.history hε nonneg good.1 before.frozen_volume noHalf noSix i oldFresh with result | opening
    · exact result
    · exact False.elim (absent ⟨i, oldEmpty, opening⟩)
  have low := execution.no_low hε good.1 before.frozen_volume good.2.1
  have noPairs : tagCount after.final.tag .quarterTwo = 0 := by
    by_contra positive
    have weight := after.top_saturated_of_pairs_no_low_empty hε feasible low empty (Nat.pos_of_ne_zero positive)
    apply notSaturated
    unfold TopSaturated
    rw [after.virtual_weight]
    exact weight
  exact after.fresh_reserve_contradiction hε feasible bins many fresh (no_empty_count empty) low noPairs noSix

end BinStretching.Starting
