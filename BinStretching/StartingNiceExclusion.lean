module

public import BinStretching.StartingDominantSingleton

/-! # A light complete bin makes every further nice arrival create surplus -/

@[expose] public section

namespace BinStretching.Starting

theorem dispatch_with_complete_routes {m : ℕ} {ε x : ℝ} {s : State m}
    (b : Fin m) (available : (s.tag b).availableComplete = true) (active : s.tag b ≠ .frozen)
    (fits : s.assigned b + x ≤ 18 - 2 * ε) (choice : Choice m)
    (found : dispatch ε s x = some choice) :
    s.tag choice.bin = .quarterBig ∨ (s.tag choice.bin).availableComplete = true := by
  by_contra absent
  unfold dispatch stepOneQueries at found
  simp only [List.cons_append] at found
  have first := runQueries_skip _ _ choice found (by
    intro selected
    exact absent (Or.inl (runQuery_spec ε s x _ choice selected).2.1.2))
  have second := runQueries_skip _ _ choice first.2 (by
    intro selected
    exact absent (Or.inr (runQuery_spec ε s x _ choice selected).2.1))
  exact (runQuery_none ε s x _).mp second.1 b ⟨available, active, fits⟩

theorem dispatch_nice_surplus {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (nice : ItemKind.nice.Range ε x)
    (b : Fin m) (complete : s.tag b = .complete) (light : s.assigned b ≤ 12)
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    6 ≤ (((postprocess ε (put s choice.bin x choice.target) choice).virtual choice.bin).map (bigWeight ε)).sum := by
  have fits : s.assigned b + x ≤ 18 - 2 * ε := by linarith [nice.2]
  have route := dispatch_with_complete_routes b (by simp [complete, Tag.availableComplete]) (by simp [complete]) fits choice found
  have units := (contents choice.bin).big_units hε
  have lower : 4 ≤ ((s.virtual choice.bin).map (bigWeight ε)).sum := by
    rcases route with tag | available
    · simpa only [tag, Tag.bigUnits] using units
    · cases tag : s.tag choice.bin <;> simp_all [Tag.availableComplete, Tag.bigUnits]; omega
  have incoming := bigWeight_above_nice nice.1
  rw [postprocess_bin_weight hε _ _ (bigWeight ε) (Or.inl rfl)]
  simp only [put, Function.update_self, List.map_cons, List.sum_cons]
  omega

theorem advance_no_nice_with_light_complete {m : ℕ} {ε x : ℝ} {s t : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s)
    (b : Fin m) (complete : s.tag b = .complete) (light : s.assigned b ≤ 12)
    (step : advance ε s x = some t) (noSix : ∀ i, ((t.virtual i).map (bigWeight ε)).sum < 6) :
    classify ε x ≠ .nice := by
  intro kind
  have nice := classify_range ε x
  rw [kind] at nice
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact not_le_of_gt (noSix choice.bin) (dispatch_nice_surplus hε contents nice b complete light choice found)

theorem FirstFitAvoidingTrace.no_nice_after_late_complete {m : ℕ} {ε : ℝ} {past processed arrivals earlier : List ℝ}
    {s t : State m} (execution : FirstFitAvoidingTrace ε s arrivals t)
    (before : Result m ε past) (hε : Admissible ε) (dense : DenseComplete ε before.final)
    (prefixTrace : Trace ε (initial m) processed s) (prefixNonneg : ∀ x ∈ processed, 0 ≤ x)
    (fromBefore : run ε before.final earlier = some s) (nonneg : ∀ x ∈ arrivals, 0 ≤ x)
    (noSix : ∀ i, ((t.virtual i).map (bigWeight ε)).sum < 6)
    (b : Fin m) (new : before.final.tag b = .empty) (complete : s.tag b = .complete) (light : s.assigned b ≤ 12) :
    ∀ x ∈ arrivals, classify ε x ≠ .nice := by
  induction execution generalizing processed earlier with
  | nil => simp
  | @cons s next t x rest notFirstFit step later ih =>
    let current := prefixTrace.prefixResult hε prefixNonneg
    have nextNoSix := run_no_six_before hε later.trace.run noSix
    have notNice := advance_no_nice_with_light_complete hε current.history.state.ready.contents b complete light step nextNoSix
    have unchanged := before.late_complete_data_unchanged current hε dense earlier fromBefore notFirstFit next step nextNoSix b new complete
    let after := current.afterPrescribed hε (nonneg x (by simp)) next step
    have nextRun : run ε before.final (earlier ++ [x]) = some next := by
      rw [run_append, fromBefore]
      simp only [Option.bind_some, run, step]
    have nextLight : next.assigned b ≤ 12 := by rw [unchanged.2.2]; exact light
    have tail := ih after.trace after.consumed_nonneg nextRun (fun y member => nonneg y (List.mem_cons_of_mem _ member))
      noSix unchanged.1 nextLight
    intro y member
    rcases List.mem_cons.mp member with rfl | old
    · exact notNice
    · exact tail y old

end BinStretching.Starting
