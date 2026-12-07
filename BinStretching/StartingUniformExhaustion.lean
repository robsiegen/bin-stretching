module

public import BinStretching.StartingCompletionRange
public import BinStretching.FillUpEarlyStageComplete
public import BinStretching.FillUpStageThreeComplete
public import BinStretching.FillUpStageThreeHighComplete
public import BinStretching.FillUpStageFourComplete
public import BinStretching.StartingPairTopSaturation
public import BinStretching.FillUpSequentialComplete

/-! # The finite exhaustion proof holds for every certified fill-up run

This includes the single-arrival sequential driver, independently of any
whole-input choices in the existence-based result constructor.
-/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Checkpoint.anyFillUp_lowWitness_no_exhaustion {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (trigger : Trigger ε checkpoint.final)
    (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε checkpoint.final)
      ((checkpoint.transitionResult trigger).liveCredit hε) initialΦ ε
      (liveUnused ε checkpoint.final) (liveClasses ε checkpoint.final) future
      (checkpoint.transitionResult trigger).liveOrder)
    (feasible : ListFeasible m (checkpoint.consumed ++ future)) (range : CompletionRange ε m)
    (exhausted : Exhausted (liveClasses ε checkpoint.final) fill.final.prepared.state)
    (barrier : Fin (liveBins ε checkpoint.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε checkpoint.final).lowKinds) : False := by
  have low := count_positive checkpoint.final.tag Tag.lowStart (liveAddress ε checkpoint.final barrier)
    ((mem_liveClasses_lowKinds _ _ _).mp kind)
  have mass := checkpoint.residual_positive_fraction hε (by have := range.1; omega) low
  have bins : (64000064 : ℝ) ≤ m := by exact_mod_cast range.1
  have realMass : (1000000 : ℝ) ≤ (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete := by linarith
  have residual : 1000000 ≤ m - count checkpoint.final.tag Tag.heavyComplete := by
    have bound := realMass
    rw [← Nat.cast_sub (count_le_bins checkpoint.final.tag Tag.heavyComplete)] at bound
    exact_mod_cast bound
  have early (beforeThree : stageRank fill.final.prepared.state.base.table.stage ≤ 1) : False := by
    rcases range.2 with rational | ⟨strict, margin⟩
    · subst ε
      exact checkpoint.beforeThree_no_exhaustion hε trigger initialΦ fill feasible exhausted beforeThree barrier witness kind residual
    · have paid := mul_le_mul_of_nonneg_left mass.le strict.le
      exact checkpoint.beforeThree_no_exhaustion_general hε trigger initialΦ fill feasible exhausted beforeThree
        barrier witness kind residual strict (margin.trans paid)
  cases stage : fill.final.prepared.state.base.table.stage
  · exact early (by simp [stage, stageRank])
  · exact early (by simp [stage, stageRank])
  · by_cases lowBeta : (fillUpClasses ε checkpoint.final).betaInitial ≤ (9 - ε) / 2
    · have bound := checkpoint.stageThreeA_execution_size_bound hε trigger initialΦ fill feasible exhausted stage lowBeta barrier witness kind (by omega)
      linarith only [bound, realMass]
    · have bound := checkpoint.stageThreeB_execution_size_bound hε trigger initialΦ fill feasible exhausted stage (lt_of_not_ge lowBeta) barrier witness kind (by omega)
      linarith only [bound, realMass]
  · have bound := checkpoint.stageFour_execution_size_bound hε trigger initialΦ fill feasible exhausted stage barrier witness kind (by omega)
    linarith only [bound, realMass]

theorem Checkpoint.anyFillUp_exhausted_top_weight {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (trigger : Trigger ε checkpoint.final)
    (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε checkpoint.final)
      ((checkpoint.transitionResult trigger).liveCredit hε) initialΦ ε
      (liveUnused ε checkpoint.final) (liveClasses ε checkpoint.final) future
      (checkpoint.transitionResult trigger).liveOrder)
    (feasible : ListFeasible m (checkpoint.consumed ++ future)) (range : CompletionRange ε m)
    (exhausted : Exhausted (liveClasses ε checkpoint.final) fill.final.prepared.state) :
    4 * m ≤ (checkpoint.consumed.map (topWeight ε)).sum + (fill.consumed.map (topWeight ε)).sum := by
  have noLow : outside fill.final.prepared.state.base.physical.pool ∩ (liveClasses ε checkpoint.final).lowKinds = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro barrier member
    exact checkpoint.anyFillUp_lowWitness_no_exhaustion hε trigger initialΦ fill feasible range exhausted
      barrier (Finset.mem_inter.mp member).1 (Finset.mem_inter.mp member).2
  exact (checkpoint.transitionResult trigger).noLow_top_saturation hε initialΦ fill exhausted noLow

theorem Checkpoint.anyFillUp_resolves {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (trigger : Trigger ε checkpoint.final)
    (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε checkpoint.final)
      ((checkpoint.transitionResult trigger).liveCredit hε) initialΦ ε
      (liveUnused ε checkpoint.final) (liveClasses ε checkpoint.final) future
      (checkpoint.transitionResult trigger).liveOrder)
    (feasible : ListFeasible m (checkpoint.consumed ++ future)) (range : CompletionRange ε m) :
    fill.remaining = [] ∨
      4 * m ≤ (checkpoint.consumed.map (topWeight ε)).sum + (fill.consumed.map (topWeight ε)).sum := by
  by_cases finished : fill.remaining = []
  · exact Or.inl finished
  have exhausted := fill.exhausted_if_unpacked finished
  exact Or.inr (checkpoint.anyFillUp_exhausted_top_weight hε trigger initialΦ fill feasible range exhausted)

noncomputable def Result.toSequentialFillUp {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε result.final) :
    FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      (12 * (m : ℝ) - result.consumed.sum) ε (liveUnused ε result.final) (liveClasses ε result.final)
      result.remaining result.liveOrder :=
  FillUpPolicy.sequentialFillUp _ _ _ _ _ _ _ hε (result.live_geometry hε) (result.live_capacity hε)
    result.live_empty_initial (result.remaining_account_nonneg feasible) (result.live_budget hε trigger)
    (result.remaining_sizes feasible) (result.remaining_volume feasible) result.liveOrder

theorem Checkpoint.sequentialFillUp_resolves {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε checkpoint.final) (range : CompletionRange ε m) :
    let fill := (checkpoint.transitionResult trigger).toSequentialFillUp hε feasible trigger
    fill.remaining = [] ∨
      4 * m ≤ (checkpoint.consumed.map (topWeight ε)).sum + (fill.consumed.map (topWeight ε)).sum :=
  checkpoint.anyFillUp_resolves hε trigger _ _ (by simpa only [Checkpoint.transitionResult, ← checkpoint.inputSplit] using feasible) range

end BinStretching.Starting
