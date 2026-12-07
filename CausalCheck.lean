import BinStretching
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace StartingTransitionCheck
open BinStretching BinStretching.Starting

private theorem admissible : Admissible (1 / 33 : ℝ) := by norm_num [Admissible]

noncomputable def input : List ℝ := [2, 7 / 2, 11 / 2, 6, 13 / 2, 8, 19 / 2, 10, 12]

private theorem sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12 := by
  intro x member
  simp only [input, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

noncomputable def result : Result 20 (1 / 33 : ℝ) input := startingPhase admissible input sizes

theorem all_items_packed : result.remaining = [] := by
  apply result.complete_of_short admissible (fun x member => (sizes x member).1)
  · norm_num [input]
  · norm_num [input]

theorem input_preserved : (Starting.items result.final.physical).Perm input := by
  have split := result.inputSplit
  rw [all_items_packed, List.append_nil] at split
  simpa only [← split] using result.items

theorem physical_capacity : ∀ b, (result.final.physical b).sum ≤ 18 - 2 * (1 / 33 : ℝ) := result.capacity

theorem fillup_geometry : FillUpPolicy.Geometry (1 / 33 : ℝ)
    (fillUpInitial (1 / 33) result.final) (result.orderedCredit admissible).first
    (fillUpUnused (1 / 33) result.final) (fillUpClasses (1 / 33) result.final) := result.geometry admissible

theorem quarter_balance : (quarterCounts result.final.tag).Balanced := result.history.state.balanced

/-- Regression check: another insertion into an already complete bin
must not repeat the admission transfer for a newly created quarter-five bin. -/
theorem existing_complete_not_readmitted {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m)
    (normalized : Normalized s.tag) (existing : choice.rule = .complete) : postprocess ε s choice = s := by
  simp only [postprocess, existing, ite_true]
  exact normalizeState_eq normalized

#print axioms result
#print axioms all_items_packed
#print axioms input_preserved
#print axioms physical_capacity
#print axioms fillup_geometry
#print axioms quarter_balance
#print axioms existing_complete_not_readmitted

theorem offline_feasible : ListFeasible 20 input := by
  classical
  refine ⟨fun i => (sizes (input.get i) (List.get_mem _ _)).1, ?_⟩
  let assignment : Fin input.length → Fin 20 := fun i => ⟨i.val, by have := i.isLt; norm_num [input] at *; omega⟩
  refine ⟨assignment, ?_⟩
  intro b
  by_cases occupied : b.val < input.length
  · let i : Fin input.length := ⟨b.val, occupied⟩
    have sameBin : ∀ j, assignment j = b ↔ j = i := by
      intro j
      constructor
      · intro same; apply Fin.ext; exact congrArg (fun k : Fin 20 => k.val) same
      · intro same; subst j; apply Fin.ext; rfl
    simp only [binSum, sameBin, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (sizes (input.get i) (List.get_mem _ _)).2
  · have empty : ∀ j, assignment j ≠ b := by
      intro j same
      have equal := congrArg (fun k : Fin 20 => k.val) same
      have bound := j.isLt
      change j.val = b.val at equal
      omega
    simp [binSum, empty]

theorem actual_large_weight :
    4 * (count result.final.tag Tag.completeBin - tagCount result.final.tag .niceThree) ≤
      (result.consumed.map (largeWeight (1 / 33))).sum := result.arrived_large_weight admissible

theorem actual_big_threat :
    weightThreat 20 (bigWeight (1 / 33)) result.consumed ≤
      20 - count result.final.tag Tag.topBlockedWithoutPair := result.big_threat admissible offline_feasible

theorem actual_large_threat :
    weightThreat 20 (largeWeight (1 / 33)) result.consumed ≤
      20 - (count result.final.tag Tag.completeBin - tagCount result.final.tag .niceThree) :=
  result.large_threat admissible offline_feasible

theorem nice_weight_retained : NiceWeightSupport (1 / 33) result.final := result.nice_weight_support admissible

theorem frozen_top_weight_retained : FrozenTopInvariant (1 / 33) result.final := result.frozen_top_weight admissible

theorem firstFit_exceptions :
    (Finset.univ.filter (fun b => (result.final.tag b).completeBin = false ∧
      8 - 8 * (1 / 33 : ℝ) < (result.final.physical b).sum ∧ (result.final.physical b).sum ≤ 9 - (1 / 33 : ℝ))).card ≤ 2 := by
  classical
  exact result.firstFit_physical_exceptions admissible

#print axioms offline_feasible
#print axioms actual_large_weight
#print axioms actual_big_threat
#print axioms actual_large_threat
#print axioms nice_weight_retained
#print axioms frozen_top_weight_retained
#print axioms firstFit_exceptions


theorem actual_top_threat :
    weightThreat 20 (topWeight (1 / 33)) result.consumed ≤
      20 - (Finset.univ.filter (fun b => 6 - 2 * (1 / 33 : ℝ) < result.final.assigned b)).card :=
  result.top_threat_assigned admissible offline_feasible

theorem all_bin_exceptions :
    (Finset.univ.filter (fun b => 8 - 8 * (1 / 33 : ℝ) < result.final.assigned b ∧
      result.final.assigned b ≤ 9 - (1 / 33 : ℝ))).card ≤ 2 := by
  classical
  exact result.global_firstFit_exceptions admissible

theorem large_offline_feasible : ListFeasible 16000 input := by
  classical
  refine ⟨fun i => (sizes (input.get i) (List.get_mem _ _)).1, ?_⟩
  let assignment : Fin input.length → Fin 16000 := fun i => ⟨i.val, by have := i.isLt; norm_num [input] at *; omega⟩
  refine ⟨assignment, ?_⟩
  intro b
  by_cases occupied : b.val < input.length
  · let i : Fin input.length := ⟨b.val, occupied⟩
    have sameBin : ∀ j, assignment j = b ↔ j = i := by
      intro j
      constructor
      · intro same; apply Fin.ext; exact congrArg (fun k : Fin 16000 => k.val) same
      · intro same; subst j; apply Fin.ext; rfl
    simp only [binSum, sameBin, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (sizes (input.get i) (List.get_mem _ _)).2
  · have empty : ∀ j, assignment j ≠ b := by
      intro j same
      have equal := congrArg (fun k : Fin 16000 => k.val) same
      have bound := j.isLt
      change j.val = b.val at equal
      omega
    simp [binSum, empty]


noncomputable def checkpoint : Checkpoint 16000 (1 / 33 : ℝ) input :=
  startingUntilGood admissible (by decide) input large_offline_feasible

theorem checkpoint_complete : CompletePhysicalPacking 16000 (1 / 33 : ℝ) input := by
  apply checkpoint.complete_of_short admissible large_offline_feasible (by decide)
  · norm_num [input]
  · norm_num [input]

theorem checkpoint_capacity : ∀ b, (checkpoint.final.physical b).sum ≤ 18 - 2 * (1 / 33 : ℝ) :=
  checkpoint.capacity

theorem checkpoint_prefix_run : PackingRun (fun _ => 18 - 2 * (1 / 33 : ℝ)) (fun _ => [])
    checkpoint.consumed checkpoint.final.physical := checkpoint.prefixResult.physical_execution admissible

theorem checkpoint_resolution :
    CompletePhysicalPacking 16000 (1 / 33 : ℝ) input ∨ Trigger (1 / 33) checkpoint.final ∨ WeightBased (1 / 33) checkpoint.final :=
  checkpoint.resolve admissible large_offline_feasible (by decide)

#print axioms actual_top_threat
#print axioms all_bin_exceptions
#print axioms large_offline_feasible
#print axioms checkpoint
#print axioms checkpoint_complete
#print axioms checkpoint_capacity
#print axioms checkpoint_prefix_run
#print axioms checkpoint_resolution


theorem checkpoint_consumes_all : checkpoint.remaining = [] ∧ checkpoint.consumed = input := by
  apply checkpoint.consumes_short admissible (fun x member => (sizes x member).1)
  · norm_num [input]
  · norm_num [input]
  · norm_num [input]

theorem checkpoint_same_execution (other : Checkpoint 16000 (1 / 33 : ℝ) input) :
    checkpoint.consumed = other.consumed ∧ checkpoint.remaining = other.remaining ∧ checkpoint.final = other.final :=
  checkpoint.same_execution other

theorem checkpoint_full_run : PackingRun (fun _ => 18 - 2 * (1 / 33 : ℝ)) (fun _ => []) input checkpoint.final.physical := by
  simpa only [checkpoint_consumes_all.2] using checkpoint_prefix_run

theorem checkpoint_packs_input : (Starting.items checkpoint.final.physical).Perm input := by
  simpa only [checkpoint_consumes_all.2] using checkpoint.items

#print axioms checkpoint_consumes_all
#print axioms checkpoint_same_execution
#print axioms checkpoint_full_run
#print axioms checkpoint_packs_input


theorem checkpoint_frozen_resolution :
    checkpoint.FrozenSafeCompletion ∨ Trigger (1 / 33) checkpoint.final ∨ WeightBased (1 / 33) checkpoint.final :=
  checkpoint.resolve_frozen admissible large_offline_feasible (by decide)

theorem checkpoint_frozen_completion : checkpoint.FrozenSafeCompletion := by
  apply checkpoint.complete_from_frozen_continuation admissible checkpoint.final.physical
  · rw [checkpoint_consumes_all.1]
    exact .nil _
  · intro _ _; rfl

#print axioms checkpoint_frozen_resolution
#print axioms checkpoint_frozen_completion


theorem physical_big_weights : BinWeightExact (bigWeight (1 / 33)) result.final :=
  result.physical_bin_weights admissible _ (Or.inl rfl)

theorem physical_large_weights : BinWeightExact (largeWeight (1 / 33)) result.final :=
  result.physical_bin_weights admissible _ (Or.inr rfl)

#print axioms physical_big_weights
#print axioms physical_large_weights


theorem original_driver_guards : GuardedTrace (1 / 33 : ℝ) (initial 20) result.consumed result.final :=
  startingPhase_guarded admissible input sizes

theorem no_unresolved_weight_branch : checkpoint.FrozenSafeCompletion ∨ Trigger (1 / 33) checkpoint.final :=
  checkpoint.resolve_weightBased admissible large_offline_feasible (by decide)

/-- The public theorem needs only an actual prefixState, feasibility and the paper's good situation. -/
theorem weight_case_finishes {m : ℕ} {ε : ℝ} {arrived future : List ℝ}
    (prefixState : Result m ε arrived) (hε : Admissible ε) (positive : 0 < m)
    (feasible : ListFeasible m (prefixState.consumed ++ future)) (good : WeightBased ε prefixState.final) :
    ∃ final, PackingRun (fun _ => 18 - 2 * ε) prefixState.final.physical future final ∧
      (Starting.items final).Perm (prefixState.consumed ++ future) ∧ (∀ b, (final b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ final b → 0 ≤ x) ∧
      (∀ b, prefixState.final.tag b = .frozen → final b = prefixState.final.physical b) :=
  prefixState.weightBased_future_frozen hε positive feasible good

theorem no_fallback_failure {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : Fallback.State m}
    (certificate : Fallback.Certificate ε past s) (hε : Admissible ε) (positive : 0 < m)
    (feasible : ListFeasible m (past ++ [x])) : Fallback.advance ε s x ≠ none := by
  obtain ⟨next, step⟩ := certificate.core.advance_exists hε positive certificate.supported certificate.reserve feasible
  simp [step]

#print axioms original_driver_guards
#print axioms no_unresolved_weight_branch
#print axioms weight_case_finishes
#print axioms no_fallback_failure


/-- The same three item sizes have different legal class transitions because of their order. -/
theorem quarter_first_stays_unclassified {m : ℕ} (s : Fallback.State m) (b : Fin m)
    (tag : s.raw.tag b = .halfQuarter) (virtual : s.raw.virtual b = [601 / 100, 7 / 2]) :
    Fallback.fallbackTag (1 / 33) s (11 / 2) b = .empty := by
  have restricted := Fallback.quarterRestricted_quarterFirst (ε := (1 / 33 : ℝ)) b tag virtual
    (by norm_num [ItemKind.Range])
  simp only [Fallback.fallbackTag, restricted, ite_true]

theorem half_first_can_become_complete {m : ℕ} (s : Fallback.State m) (b : Fin m)
    (virtual : s.raw.virtual b = [7 / 2, 601 / 100]) (clean : b ∉ s.quarterOther) :
    Fallback.fallbackTag (1 / 33) s (11 / 2) b = .complete := by
  have unrestricted := Fallback.quarterRestricted_halfFirst admissible b virtual
    (by norm_num [ItemKind.Range]) clean
  have complete : LargeComplete (1 / 33) ((11 / 2) :: s.raw.virtual b) := by
    norm_num [virtual, LargeComplete, bigWeight, bigHalfWeight]
  simp only [Fallback.fallbackTag, unrestricted, ite_false, complete, ite_true]

#print axioms quarter_first_stays_unclassified
#print axioms half_first_can_become_complete

theorem live_assigned_geometry : FillUpPolicy.Geometry (1 / 33 : ℝ)
    (liveInitial (1 / 33) result.final) (result.liveCredit admissible).first
    (liveUnused (1 / 33) result.final) (liveClasses (1 / 33) result.final) := result.live_geometry admissible

theorem live_assigned_capacity : ∀ i, liveInitial (1 / 33) result.final i ≤ 18 - 2 * (1 / 33 : ℝ) :=
  result.live_capacity admissible

theorem live_credit_conserved :
    (∑ i, (result.liveCredit admissible).ignored i) = ∑ b, (result.orderedCredit admissible).ignored b :=
  result.liveCredit_total admissible

theorem live_marks_conserved :
    (liveClasses (1 / 33) result.final).marked.card = (fillUpClasses (1 / 33) result.final).marked.card :=
  liveClasses_marked_card _ _

theorem checkpoint_two_phase : checkpoint.FrozenSafeCompletion ∨
    checkpoint.FillUpExhaustion admissible large_offline_feasible :=
  checkpoint.resolve_fillUp admissible large_offline_feasible (by decide)

theorem adapter_keeps_remaining {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (c : Checkpoint m ε xs) (trigger : Trigger ε c.final) :
    (c.transitionResult trigger).remaining = c.remaining := rfl

theorem adapter_keeps_input {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (c : Checkpoint m ε xs) (trigger : Trigger ε c.final) :
    xs = (c.transitionResult trigger).consumed ++ (c.transitionResult trigger).remaining := c.inputSplit

theorem triggered_handoff_preserves_frozen {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (r : Result m ε xs) (hε : Admissible ε) (feasible : ListFeasible m xs) (trigger : Trigger ε r.final) :
    ∀ b, r.final.tag b = .frozen → (r.handoff hε feasible trigger).physical b = r.final.physical b :=
  (r.handoff hε feasible trigger).frozen

theorem triggered_handoff_exact_locations {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (r : Result m ε xs) (hε : Admissible ε) (feasible : ListFeasible m xs) (trigger : Trigger ε r.final) :
    ∀ i, (r.handoff hε feasible trigger).physical (liveAddress ε r.final i) =
      (r.toFillUp hε feasible trigger).final.prepared.state.base.physical.packing.bins i ++
        r.final.physical (liveAddress ε r.final i) := (r.handoff hε feasible trigger).locations

theorem only_actual_exhaustion_remains {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (hε : Admissible ε) (large : 16000 ≤ m) (feasible : ListFeasible m xs)
    (noExhaustion : ¬(startingUntilGood hε large xs feasible).FillUpExhaustion hε feasible) :
    (startingUntilGood hε large xs feasible).FrozenSafeCompletion :=
  (starting_two_phase_resolution hε large xs feasible).resolve_right noExhaustion

#print axioms live_assigned_geometry
#print axioms live_assigned_capacity
#print axioms live_credit_conserved
#print axioms live_marks_conserved
#print axioms checkpoint_two_phase
#print axioms adapter_keeps_remaining
#print axioms adapter_keeps_input
#print axioms triggered_handoff_preserves_frozen
#print axioms triggered_handoff_exact_locations
#print axioms only_actual_exhaustion_remains

theorem actual_checkpoint_level_budget {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (c : Checkpoint m ε xs) (hε : Admissible ε) (low : 0 < count c.final.tag Tag.lowStart) :
    regularLevelSum ε c.final ≤ (3 + ε) * ((m : ℝ) - count c.final.tag Tag.heavyComplete) + 992 :=
  c.accounting_level_budget hε low

theorem actual_checkpoint_empty_budget {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (c : Checkpoint m ε xs) (hε : Admissible ε) (low : 0 < count c.final.tag Tag.lowStart) :
    (1 - 5 * ε) * ((m : ℝ) - count c.final.tag Tag.heavyComplete) ≤
      (4 - 4 * ε) * tagCount c.final.tag .empty + 1007 := c.empty_count_budget hε low

theorem actual_checkpoint_low_budget {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (c : Checkpoint m ε xs) (hε : Admissible ε) (low : 0 < count c.final.tag Tag.lowStart) :
    6 * (1 - ε) * ((m : ℝ) - count c.final.tag Tag.heavyComplete) -
      2 * (9 - ε) * tagCount c.final.tag .empty - 3968 - 60 * (1 - ε) ≤
      3 * (1 + 7 * ε) * (lowLevelBins ε c.final).card := c.lowLevel_count hε low

theorem actual_low_partition {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (r : Result m ε xs) (hε : Admissible ε) :
    (lowLevelBins ε r.final).card ≤ (lowLevelBins ε r.final ∩ selected r.final.tag Tag.lowStart).card +
      tagCount r.final.tag .quarterOneFive + 15 := r.lowLevel_initial_coverage hε

theorem actual_low_marks {m : ℕ} {ε : ℝ} (s : State m) (hε : Admissible ε)
    (smallBeta : (fillUpClasses ε s).betaInitial ≤ (9 - ε) / 2) :
    min (tagCount s.tag .empty) (count s.tag Tag.regular) ≤ (lowLevelBins ε s).card :=
  lowLevel_count_of_lowBeta s hε smallBeta

theorem finite_stage_four_error (M e covered B C G : ℝ)
    (mass : 0 ≤ M) (b : 0 ≤ B) (c : 0 ≤ C) (g : 0 ≤ G)
    (coverage : e ≤ covered + C)
    (geometry : 6 * (1 - (1 / 33 : ℝ)) * M ≤
      3 * (1 + 7 * (1 / 33 : ℝ)) * covered + 2 * (9 - (1 / 33 : ℝ)) * e + G)
    (potential : 20 * covered + 36 * e ≤ 15 * M + B) : M ≤ 840 * (B + C + G) :=
  stageFour_finite_size_bound admissible M e covered B C G mass b c g coverage geometry potential

theorem finite_stage_three_error (M e x₁ x₂ x₃ x₄ : ℝ) (mass : 0 ≤ M) (third : 0 ≤ x₃)
    (empty : (1 - 5 * (1 / 33 : ℝ)) * M ≤ (4 - 4 * (1 / 33 : ℝ)) * e + 1007)
    (coverage : e ≤ x₁ + x₂ + x₃ + x₄)
    (bins : 4 / 3 * x₁ + 2 * x₂ + 2 * x₃ + 4 * x₄ + 3 * e ≤ M)
    (weight : 4 / 3 * x₁ + x₂ + 3 * x₃ + 4 * e ≤ M) : M ≤ 17000 := by
  have bound := stageThreeA_finite_size_bound admissible M e x₁ x₂ x₃ x₄ 0 0 0
    mass third le_rfl le_rfl le_rfl empty (by simpa using coverage) (by simpa using bins) (by simpa using weight)
  simpa using bound

#print axioms actual_checkpoint_level_budget
#print axioms actual_checkpoint_empty_budget
#print axioms actual_checkpoint_low_budget
#print axioms actual_low_partition
#print axioms actual_low_marks
#print axioms finite_stage_four_error
#print axioms finite_stage_three_error


open scoped BigOperators

theorem actual_fillup_bins {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (r : Result m ε xs) (hε : Admissible ε) (feasible : ListFeasible m xs) (trigger : Trigger ε r.final) :
    let fill := r.toFillUp hε feasible trigger
    4 / 3 * (fill.final.prepared.state.largeSourceCount : ℝ) +
      2 * ((fill.final.prepared.state.layout.methods.ff .quarter).state.opened : ℝ) +
      (∑ k, fill.final.prepared.state.layout.methods.groupBinCharge k) ≤
      (m : ℝ) - count r.final.tag Tag.heavyComplete + 29 / 3 :=
  r.fillUp_group_bin_inequality hε _ _

theorem actual_fillup_weight {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (r : Result m ε xs) (hε : Admissible ε) (feasible : ListFeasible m xs) (trigger : Trigger ε r.final) :
    let fill := r.toFillUp hε feasible trigger
    4 / 3 * (fill.final.prepared.state.largeSourceCount : ℝ) +
      ((fill.final.prepared.state.layout.methods.ff .quarter).state.opened : ℝ) +
      (∑ k, fill.final.prepared.state.layout.methods.groupLargeCharge k) ≤
      (m : ℝ) - count r.final.tag Tag.heavyComplete + 20 / 3 :=
  r.fillUp_group_weight_inequality hε _ _ (r.inputSplit ▸ feasible)

theorem actual_fillup_coarse {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (r : Result m ε xs) (hε : Admissible ε) (feasible : ListFeasible m xs) (trigger : Trigger ε r.final)
    (exhausted : FillUpPolicy.Exhausted (liveClasses ε r.final) (r.toFillUp hε feasible trigger).final.prepared.state)
    (b : Fin (liveBins ε r.final).card)
    (witness : b ∈ FillUpPolicy.outside (r.toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (notPair : b ∉ (liveClasses ε r.final).pairs) (nonempty : b ∉ (liveClasses ε r.final).empty) :
    12 * ((liveClasses ε r.final).empty.card : ℝ) ≤
      5 * ((m : ℝ) - count r.final.tag Tag.heavyComplete) + 271 / 3 :=
  r.fillUp_coarse_exhaustion hε _ _ (r.inputSplit ▸ feasible) exhausted b witness notPair nonempty

theorem actual_enough_regular {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (r : Result m ε xs) (hε : Admissible ε) (feasible : ListFeasible m xs) (trigger : Trigger ε r.final)
    (exhausted : FillUpPolicy.Exhausted (liveClasses ε r.final) (r.toFillUp hε feasible trigger).final.prepared.state)
    (b : Fin (liveBins ε r.final).card)
    (witness : b ∈ FillUpPolicy.outside (r.toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (notPair : b ∉ (liveClasses ε r.final).pairs) (nonempty : b ∉ (liveClasses ε r.final).empty)
    (large : 91 ≤ m - count r.final.tag Tag.heavyComplete) :
    tagCount r.final.tag .empty ≤ count r.final.tag Tag.regular :=
  r.enough_regular_at_exhaustion hε _ _ (r.inputSplit ▸ feasible) exhausted b witness notPair nonempty large

#print axioms actual_fillup_bins
#print axioms actual_fillup_weight
#print axioms actual_fillup_coarse
#print axioms actual_enough_regular

theorem actual_low_count_at_exhaustion {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (r : Result m ε xs) (hε : Admissible ε) (feasible : ListFeasible m xs) (trigger : Trigger ε r.final)
    (exhausted : FillUpPolicy.Exhausted (liveClasses ε r.final) (r.toFillUp hε feasible trigger).final.prepared.state)
    (b : Fin (liveBins ε r.final).card)
    (witness : b ∈ FillUpPolicy.outside (r.toFillUp hε feasible trigger).final.prepared.state.base.physical.pool)
    (notPair : b ∉ (liveClasses ε r.final).pairs) (nonempty : b ∉ (liveClasses ε r.final).empty)
    (large : 91 ≤ m - count r.final.tag Tag.heavyComplete)
    (lowBeta : (fillUpClasses ε r.final).betaInitial ≤ (9 - ε) / 2) :
    tagCount r.final.tag .empty ≤ (lowLevelBins ε r.final).card :=
  r.empty_le_lowLevel_at_exhaustion hε _ _ (r.inputSplit ▸ feasible) exhausted b witness notPair nonempty large lowBeta

#print axioms actual_low_count_at_exhaustion

theorem explicit_large_offline_feasible : ListFeasible 64000064 input := by
  classical
  refine ⟨fun i => (sizes (input.get i) (List.get_mem _ _)).1, ?_⟩
  let assignment : Fin input.length → Fin 64000064 := fun i => ⟨i.val, by have := i.isLt; norm_num [input] at *; omega⟩
  refine ⟨assignment, ?_⟩
  intro b
  by_cases occupied : b.val < input.length
  · let i : Fin input.length := ⟨b.val, occupied⟩
    have sameBin : ∀ j, assignment j = b ↔ j = i := by
      intro j
      constructor
      · intro same; apply Fin.ext; exact congrArg (fun k : Fin 64000064 => k.val) same
      · intro same; subst j; apply Fin.ext; rfl
    simp only [binSum, sameBin, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (sizes (input.get i) (List.get_mem _ _)).2
  · have empty : ∀ j, assignment j ≠ b := by
      intro j same
      have equal := congrArg (fun k : Fin 64000064 => k.val) same
      have bound := j.isLt
      change j.val = b.val at equal
      omega
    simp [binSum, empty]



theorem explicit_large_completion : CompletePhysicalPacking 64000064 (1 / 33 : ℝ) input :=
  complete_physical_packing_large (by omega) input explicit_large_offline_feasible

theorem all_stage_frozen_completion {m : ℕ} {xs : List ℝ}
    (c : Checkpoint m (1 / 33 : ℝ) xs) (feasible : ListFeasible m xs) (large : 64000064 ≤ m) :
    c.FrozenSafeCompletion := c.complete_large admissible feasible large

theorem actual_pair_only_saturates {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (r : Result m ε xs) (hε : Admissible ε) (feasible : ListFeasible m xs) (trigger : Trigger ε r.final)
    (exhausted : FillUpPolicy.Exhausted (liveClasses ε r.final) (r.toFillUp hε feasible trigger).final.prepared.state)
    (noLow : FillUpPolicy.outside (r.toFillUp hε feasible trigger).final.prepared.state.base.physical.pool ∩
      (liveClasses ε r.final).lowKinds = ∅) :
    4 * m ≤ (r.consumed.map (topWeight ε)).sum + ((r.toFillUp hε feasible trigger).consumed.map (topWeight ε)).sum :=
  r.noLow_top_saturation hε _ _ exhausted noLow

theorem actual_pair_only_frozen_continuation {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (c : Checkpoint m ε xs) (hε : Admissible ε) (feasible : ListFeasible m xs) (positive : 0 < m)
    (exhaustion : c.NoLowFillUpExhaustion hε feasible) : c.FrozenSafeCompletion :=
  c.noLow_completion hε feasible positive exhaustion

theorem eventual_strict_interval {ε : ℝ} (lower : (1 : ℝ) / 33 ≤ ε)
    (upper : ε < 2 * Real.sqrt (19 / 3 : ℝ) - 5) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ xs : List ℝ, ListFeasible m xs → CompletePhysicalPacking m ε xs :=
  manuscript_interval_physical_completion lower upper

theorem eventual_one_over_31 :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ xs : List ℝ, ListFeasible m xs →
      CompletePhysicalPacking m (1 / 31 : ℝ) xs := by
  apply complete_physical_packing_eventually
  · norm_num [Admissible]
  · norm_num

theorem exact_capacity_ratio : (18 - 2 * (1 / 33 : ℝ)) / 12 = 148 / 99 := by norm_num

#print axioms explicit_large_offline_feasible
#print axioms explicit_large_completion
#print axioms all_stage_frozen_completion
#print axioms actual_pair_only_saturates
#print axioms actual_pair_only_frozen_continuation
#print axioms eventual_strict_interval
#print axioms eventual_one_over_31
#print axioms exact_capacity_ratio


theorem sequential_actual_resolution {m : ℕ} {xs : List ℝ}
    (c : Checkpoint m (1 / 33 : ℝ) xs) (feasible : ListFeasible m xs)
    (trigger : Trigger (1 / 33 : ℝ) c.final) (large : 64000064 ≤ m) :
    let fill := (c.transitionResult trigger).toSequentialFillUp admissible feasible trigger
    fill.remaining = [] ∨ 4 * m ≤ (c.consumed.map (topWeight (1 / 33))).sum +
      (fill.consumed.map (topWeight (1 / 33))).sum :=
  c.sequentialFillUp_resolves admissible feasible trigger ⟨large, Or.inl rfl⟩

theorem prescribed_handoff_retained {m : ℕ} {xs : List ℝ}
    (c : Checkpoint m (1 / 33 : ℝ) xs) (feasible : ListFeasible m xs)
    (trigger : Trigger (1 / 33 : ℝ) c.final) (large : 64000064 ≤ m)
    (handoff : FillUpHandoff (c.transitionResult trigger) admissible feasible trigger) :
    ∃ final : Fin m → List ℝ,
      PackingRun (fun _ => 18 - 2 * (1 / 33 : ℝ)) handoff.physical
        ((c.transitionResult trigger).toFillUp admissible feasible trigger).remaining final ∧
      (∀ b, c.final.tag b = .frozen → final b = handoff.physical b) :=
  c.handoff_continuation admissible feasible trigger ⟨large, Or.inl rfl⟩ handoff

theorem stopped_checkpoint_independent_of_future {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (c : Checkpoint m ε xs) (suffix : List ℝ) (unfinished : c.remaining ≠ [])
    (extended : Checkpoint m ε (xs ++ suffix)) :
    extended.consumed = c.consumed ∧ extended.remaining = c.remaining ++ suffix ∧ extended.final = c.final :=
  c.unfinished_extension_same suffix unfinished extended

theorem causal_strategy_obligation (ε : ℝ) :
    OnlinePacking.EventuallyOnline ε ↔ ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ family : OnlinePacking.AssignmentFamily m, OnlinePacking.PrefixConsistent family ∧
        OnlinePacking.CapacityBound (18 - 2 * ε) family :=
  OnlinePacking.eventuallyOnline_iff_consistent_assignments ε

#print axioms sequential_actual_resolution
#print axioms prescribed_handoff_retained
#print axioms stopped_checkpoint_independent_of_future
#print axioms causal_strategy_obligation


theorem firstFit_causal_physical {m v : ℕ} {capacity : ℝ}
    (index : Fin v → Fin m) (injective : Function.Injective index) (initial : Fin v → ℝ)
    {middle final : Fin v → List ℝ} {xs ys : List ℝ}
    (before : FirstFitRun (fun i => capacity - initial i) (fun _ => []) xs middle)
    (extended : FirstFitRun (fun i => capacity - initial i) (fun _ => []) (xs ++ ys) final)
    (physical : Fin m → List ℝ) (upper : ∀ i, (physical (index i)).sum ≤ initial i) :
    ∃ middlePhysical finalPhysical,
      PackingRun (fun _ => capacity) physical xs middlePhysical ∧
      PackingRun (fun _ => capacity) middlePhysical ys finalPhysical ∧
      (∀ i, middlePhysical (index i) = middle i ++ physical (index i)) ∧
      (∀ i, finalPhysical (index i) = final i ++ physical (index i)) := by
  obtain ⟨mid, run, locations, outside⟩ := Starting.FirstFitRun.physical_exact_from_empty index injective initial before physical upper
  have later := before.prefix_continuation extended
  obtain ⟨finish, rest, finalLocations, _⟩ := Starting.FirstFitRun.physical_exact index injective initial later physical mid upper locations outside
  exact ⟨mid, finish, run, rest, locations, finalLocations⟩

theorem sequential_exhaustion_top_even_if_finished {m : ℕ} {xs : List ℝ}
    (c : Checkpoint m (1 / 33 : ℝ) xs) (feasible : ListFeasible m xs)
    (trigger : Trigger (1 / 33 : ℝ) c.final) (large : 64000064 ≤ m)
    (exhausted : FillUpPolicy.Exhausted (liveClasses (1 / 33 : ℝ) c.final)
      ((c.transitionResult trigger).toSequentialFillUp admissible feasible trigger).final.prepared.state) :
    4 * m ≤ (c.consumed.map (topWeight (1 / 33))).sum +
      (((c.transitionResult trigger).toSequentialFillUp admissible feasible trigger).consumed.map (topWeight (1 / 33))).sum :=
  c.anyFillUp_exhausted_top_weight admissible trigger _ _
    (by simpa only [Checkpoint.transitionResult, ← c.inputSplit] using feasible) ⟨large, Or.inl rfl⟩ exhausted

#print axioms firstFit_causal_physical
#print axioms sequential_exhaustion_top_even_if_finished


theorem feasible_family_causal_strategy {m : ℕ} (capacity : ℝ)
    (family : OnlinePacking.AssignmentFamily m)
    (consistent : OnlinePacking.PrefixConsistentOnFeasible family)
    (bounded : OnlinePacking.CapacityBound capacity family) :
    (OnlinePacking.familyStrategy family).Correct capacity :=
  OnlinePacking.familyStrategy_correct_on_feasible consistent bounded

theorem feasible_family_keeps_actual_assignment {m : ℕ}
    (family : OnlinePacking.AssignmentFamily m)
    (consistent : OnlinePacking.PrefixConsistentOnFeasible family)
    (xs : List ℝ) (feasible : ListFeasible m xs) :
    (OnlinePacking.familyStrategy family).assignment xs = family xs :=
  OnlinePacking.familyStrategy_assignment_on_feasible family consistent feasible

theorem feasible_families_eventual_online (ε : ℝ)
    (families : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ family : OnlinePacking.AssignmentFamily m,
        OnlinePacking.PrefixConsistentOnFeasible family ∧
        OnlinePacking.CapacityBound (18 - 2 * ε) family) :
    OnlinePacking.EventuallyOnline ε :=
  (OnlinePacking.eventuallyOnline_iff_feasible_consistent_assignments ε).mpr families

#print axioms feasible_family_causal_strategy
#print axioms feasible_family_keeps_actual_assignment
#print axioms feasible_families_eventual_online


theorem starting_prefix_continues_exactly {m : ℕ} {ε : ℝ}
    (hε : Admissible ε) (large : 16000 ≤ m) (arrived suffix : List ℝ)
    (feasible : ListFeasible m (arrived ++ suffix)) :
    let before := startingUntilGood hε large arrived feasible.prefix
    let after := startingUntilGood hε large (arrived ++ suffix) feasible
    ∃ later : List ℝ, after.consumed = before.consumed ++ later ∧
      UntilGoodTrace ε before.final later after.final :=
  startingUntilGood_extension_trace hε large arrived suffix feasible

#print axioms starting_prefix_continues_exactly


theorem fallback_firstFit_unique_safe {m : ℕ} {ε : ℝ} {past future : List ℝ}
    {s : Fallback.State m} (core : Fallback.Core ε past s) (hε : Admissible ε)
    (support : Fallback.Supported ε past s) (feasible : ListFeasible m (past ++ future))
    (good : FirstFitGood ε s.raw) :
    ∃! final, Fallback.ExactFirstFitCompletion ε s future final ∧
      (∀ b, s.raw.tag b = .frozen → final b = s.raw.physical b) := by
  obtain ⟨final, exactRun, frozen⟩ := core.firstFitGood_exact hε support feasible good
  exact ⟨final, ⟨exactRun, frozen⟩, fun other alternative => alternative.1.unique exactRun⟩

theorem fallback_firstFit_physical_suffix {m : ℕ} {ε : ℝ} {past arrived suffix : List ℝ}
    {s : Fallback.State m} (core : Fallback.Core ε past s) (hε : Admissible ε)
    (support : Fallback.Supported ε past s)
    (feasible : ListFeasible m (past ++ (arrived ++ suffix)))
    (good : FirstFitGood ε s.raw) :
    ∃ middle final, Fallback.ExactFirstFitCompletion ε s arrived middle ∧
      Fallback.ExactFirstFitCompletion ε s (arrived ++ suffix) final ∧
      PackingRun (fun _ => 18 - 2 * ε) middle suffix final := by
  have earlier : ListFeasible m (past ++ arrived) := by
    have whole : ListFeasible m ((past ++ arrived) ++ suffix) := by
      simpa only [List.append_assoc] using feasible
    exact whole.prefix
  obtain ⟨middle, before, _⟩ := core.firstFitGood_exact hε support earlier good
  obtain ⟨final, extended, _⟩ := core.firstFitGood_exact hε support feasible good
  have upper : ∀ i, (s.raw.physical (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i)).sum ≤
      firstFitInitial ε s.raw i := by
    intro i
    have active : s.raw.tag (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i) ≠ .frozen := by
      intro frozen
      have lower := core.ledger.frozen _ frozen
      have bound := (core.ledger.firstFitInitial_bounds i).2
      change s.raw.assigned (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i) ≤ 8 - 8 * ε at bound
      linarith [hε.1]
    simpa only [firstFitInitial] using core.ledger.account.2.2 _ active
  exact ⟨middle, final, before, extended, before.prefix_continuation extended upper⟩

#print axioms fallback_firstFit_unique_safe
#print axioms fallback_firstFit_physical_suffix


/- Additional integration checks for the uniform online main theorem. -/

theorem main_quantifiers_and_consistency {ε : ℝ}
    (lower : (1 : ℝ) / 33 ≤ ε) (upper : ε < 2 * Real.sqrt (19 / 3 : ℝ) - 5) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ strategy : OnlinePacking.Strategy m,
      OnlinePacking.PrefixConsistent strategy.assignment ∧
      ∀ xs : List ℝ, OnlinePacking.UnitFeasible m xs →
        ∀ b : Fin m, binSum (strategy.assignment xs) xs.get b ≤ 3 / 2 - ε / 6 := by
  obtain ⟨N, strategies⟩ := OnlinePacking.manuscript_main lower upper
  refine ⟨N, ?_⟩
  intro m large
  obtain ⟨strategy, correct⟩ := strategies m large
  exact ⟨strategy, strategy.assignment_prefix_consistent, correct⟩

theorem rational_endpoint_actual_strategy :
    ∃ strategy : OnlinePacking.Strategy 64000064, strategy.UnitCorrect (148 / 99) :=
  OnlinePacking.ratio_148_over_99 (by omega)

theorem epsilon_one_over_31_online : OnlinePacking.EventuallyUnitOnline (3 / 2 - (1 / 31 : ℝ) / 6) := by
  apply OnlinePacking.EventuallyOnline.normalized
  apply Starting.eventually_online
  · constructor <;> norm_num
  · norm_num

theorem claimed_limit_and_approximation : OnlinePacking.limitingRatio < 1.494463 ∧
    ∀ δ : ℝ, 0 < δ → ∃ ratio : ℝ, OnlinePacking.limitingRatio < ratio ∧
      ratio < OnlinePacking.limitingRatio + δ ∧ OnlinePacking.EventuallyUnitOnline ratio :=
  ⟨OnlinePacking.limitingRatio_lt_decimal, fun _ positive => OnlinePacking.ratios_arbitrarily_close positive⟩

def unitDuplicateInput : List ℝ := [0, 1, 1, 0]

def unitDuplicateAssignment {m : ℕ} (large : 2 ≤ m) (i : Fin unitDuplicateInput.length) : Fin m :=
  if i.val = 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem unitDuplicate_feasible {m : ℕ} (large : 2 ≤ m) : OnlinePacking.UnitFeasible m unitDuplicateInput := by
  classical
  refine ⟨?_, unitDuplicateAssignment large, ?_⟩
  · intro i
    fin_cases i <;> norm_num [unitDuplicateInput]
  · intro b
    change (∑ i : Fin 4, if unitDuplicateAssignment large i = b then unitDuplicateInput.get i else 0) ≤ 1
    simp only [Fin.sum_univ_succ]
    by_cases zero : b = ⟨0, by omega⟩
    · subst b
      norm_num [binSum, unitDuplicateAssignment, List.get_eq_getElem, unitDuplicateInput, Fin.sum_univ_succ]
      change (0 : ℝ) + (1 + 0) ≤ 1
      norm_num
    · by_cases one : b = ⟨1, by omega⟩
      · subst b
        norm_num [binSum, unitDuplicateAssignment, List.get_eq_getElem, unitDuplicateInput, Fin.sum_univ_succ]
        change (1 : ℝ) ≤ 1
        norm_num
      · have zero' : (⟨0, by omega⟩ : Fin m) ≠ b := Ne.symm zero
        have one' : (⟨1, by omega⟩ : Fin m) ≠ b := Ne.symm one
        norm_num [binSum, unitDuplicateAssignment, List.get_eq_getElem, unitDuplicateInput, Fin.sum_univ_succ, zero', one']

theorem actual_strategy_handles_zero_and_repeated_items :
    ∃ strategy : OnlinePacking.Strategy 64000064,
      strategy.UnitCorrect (148 / 99) ∧
      (∀ b, binSum (strategy.assignment unitDuplicateInput) unitDuplicateInput.get b ≤ 148 / 99) ∧
      (∀ suffix (i : Fin unitDuplicateInput.length),
        strategy.assignment (unitDuplicateInput ++ suffix)
          ⟨i.val, by simp only [List.length_append]; omega⟩ = strategy.assignment unitDuplicateInput i) := by
  obtain ⟨strategy, correct⟩ := rational_endpoint_actual_strategy
  exact ⟨strategy, correct, correct _ (unitDuplicate_feasible (by omega)),
    strategy.assignment_prefix_consistent unitDuplicateInput⟩

theorem normalized_prefixes_safe {m : ℕ} {ratio : ℝ} {strategy : OnlinePacking.Strategy m}
    (correct : strategy.UnitCorrect ratio) {front rest : List ℝ}
    (feasible : OnlinePacking.UnitFeasible m (front ++ rest)) :
    ∀ b, strategy.prefixLoad front b ≤ ratio := correct.prefix_bound feasible

theorem local_certificates_give_online_strategy {m : ℕ} {capacity : ℝ}
    (machine : OnlinePacking.CertifiedMachine m capacity [])
    (empty : machine.physical machine.initial = fun _ => []) (positive : 0 < m) (nonneg : 0 ≤ capacity) :
    ∃ strategy : OnlinePacking.Strategy m, strategy.Correct capacity :=
  machine.exists_strategy empty positive nonneg

theorem all_good_situations_causal {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (checkpoint : Checkpoint m ε xs) (hε : Admissible ε) (positive : 0 < m)
    (good : GoodState ε checkpoint.final) :
    OnlinePacking.CanContinue (18 - 2 * ε) checkpoint.consumed checkpoint.final.physical :=
  checkpoint.good_canContinue hε positive good

theorem fillup_switch_keeps_actual_physical_state {m : ℕ} {ε : ℝ} {xs : List ℝ}
    (checkpoint : Checkpoint m ε xs) (hε : Admissible ε)
    (feasible : ListFeasible m checkpoint.consumed) (trigger : Trigger ε checkpoint.final)
    (range : CompletionRange ε m) :
    ∃ continuation : OnlinePacking.CausalContinuation m (18 - 2 * ε) checkpoint.consumed,
      continuation.state [] = checkpoint.final.physical ∧
      ∀ observed suffix, ListFeasible m (checkpoint.consumed ++ (observed ++ suffix)) →
        PackingRun (fun _ => 18 - 2 * ε) (continuation.state observed) suffix
          (continuation.state (observed ++ suffix)) := by
  obtain ⟨continuation, empty⟩ := checkpoint.fillUp_canContinue hε feasible trigger range
  exact ⟨continuation, empty, continuation.append⟩

#print axioms main_quantifiers_and_consistency
#print axioms rational_endpoint_actual_strategy
#print axioms epsilon_one_over_31_online
#print axioms claimed_limit_and_approximation
#print axioms unitDuplicateInput
#print axioms unitDuplicateAssignment
#print axioms unitDuplicate_feasible
#print axioms actual_strategy_handles_zero_and_repeated_items
#print axioms normalized_prefixes_safe
#print axioms local_certificates_give_online_strategy
#print axioms all_good_situations_causal
#print axioms fillup_switch_keeps_actual_physical_state


theorem rational_endpoint_irreversible_execution :
    ∃ strategy : OnlinePacking.Strategy 64000064, strategy.UnitCorrect (148 / 99) ∧
      ∀ xs, OnlinePacking.UnitFeasible 64000064 xs →
        PackingRun (fun _ => (148 / 99 : ℝ)) (fun _ => []) xs (strategy.physicalBins xs) ∧
        (Starting.items (strategy.physicalBins xs)).Perm xs ∧
        (∀ b, (strategy.physicalBins xs b).sum ≤ 148 / 99) ∧
        (∀ b x, x ∈ strategy.physicalBins xs b → 0 ≤ x) :=
  OnlinePacking.rational_endpoint_physical (by omega)

theorem strategy_places_current_item_once {m : ℕ} (strategy : OnlinePacking.Strategy m)
    (past : List ℝ) (x : ℝ) :
    strategy.physicalBins (past ++ [x]) = Function.update (strategy.physicalBins past)
      (strategy past x) (x :: strategy.physicalBins past (strategy past x)) :=
  strategy.physicalBins_append_one past x

theorem normalized_strategy_retains_every_prefix {m : ℕ} {ratio : ℝ}
    {strategy : OnlinePacking.Strategy m} (correct : strategy.UnitCorrect ratio)
    (past future : List ℝ) (feasible : OnlinePacking.UnitFeasible m (past ++ future)) :
    PackingRun (fun _ => ratio) (strategy.physicalBins past) future (strategy.physicalBins (past ++ future)) :=
  correct.physical_continuation past future feasible

#print axioms rational_endpoint_irreversible_execution
#print axioms strategy_places_current_item_once
#print axioms normalized_strategy_retains_every_prefix

end StartingTransitionCheck
