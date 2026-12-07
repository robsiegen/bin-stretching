module

public import BinStretching.FillUpRuntime

/-! # The fill-up loop, with an update after every logical operation

A fresh-bin opening includes retirement of its predecessor. A stage
transition includes its specified retirement batch. Each such logical
operation is followed by the promotion update. The loop stops at the
first exhaustion configuration, or when all supplied input is packed.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

/-- A certified logical fill-up step. A packing step consumes the
current item; a stage step leaves it pending. Each constructor includes
the physical effect, the operation trace and the promotion update ending
at a settled runtime. A logical opening/retirement or stage/retirement
batch is handled together; intermediate elementary operations are not
asserted to be settled runtimes. This is the update convention that a
paper-to-Lean review should compare with the written algorithm. -/
inductive AlgorithmStep {m : ℕ} (initial : Fin m → ℝ) (credit : InitialCredit m)
    (initialΦ ε : ℝ) (unused special : Finset (Fin m)) (classes : Classes m) :
    {xs ys : List ℝ} → Runtime initial credit initialΦ ε unused special classes xs → List ℝ →
      Runtime initial credit initialΦ ε unused special classes ys → List ℝ → Prop
  | pack {xs} (r : Runtime initial credit initialΦ ε unused special classes xs) (x : ℝ) (tail : List ℝ)
      (available : ¬Exhausted classes r.prepared.state) (action : Action m) (b : Fin m)
      (selected : dispatch initial (fun _ => 18 - 2 * ε) classes r.prepared.state r.prepared.firstUse x = action)
      (bin : action.packedBin = some b)
      (packed : Prepared initial (fun _ => 18 - 2 * ε) credit.first initialΦ ε classes.betaInitial unused special credit.sources (x :: xs))
      (insertion : packed.state.base.physical.packing = CreditedPacking.put r.prepared.state.base.physical.packing b x)
      (trace : ActionTrace initial (fun _ => 18 - 2 * ε) credit.first ε r.prepared.state r.prepared.firstUse
        [x] [action] packed.state packed.firstUse)
      (next : Runtime initial credit initialΦ ε unused special classes (x :: xs)) (update : Updated packed next.prepared) :
      AlgorithmStep initial credit initialΦ ε unused special classes r (x :: tail) next tail
  | stage {xs} (r : Runtime initial credit initialΦ ε unused special classes xs) (x : ℝ) (tail : List ℝ)
      (available : ¬Exhausted classes r.prepared.state) (action : Action m)
      (selected : dispatch initial (fun _ => 18 - 2 * ε) classes r.prepared.state r.prepared.firstUse x = action)
      (notPacking : action.packedBin = none) (events : List (Action m)) (eventSpec : StageEvents action events)
      (changed : Prepared initial (fun _ => 18 - 2 * ε) credit.first initialΦ ε classes.betaInitial unused special credit.sources xs)
      (packing : changed.state.base.physical.packing = r.prepared.state.base.physical.packing)
      (later : stageRank r.prepared.state.base.table.stage < stageRank changed.state.base.table.stage)
      (trace : ActionTrace initial (fun _ => 18 - 2 * ε) credit.first ε r.prepared.state r.prepared.firstUse
        [] events changed.state changed.firstUse)
      (next : Runtime initial credit initialΦ ε unused special classes xs) (update : Updated changed next.prepared) :
      AlgorithmStep initial credit initialΦ ε unused special classes r (x :: tail) next (x :: tail)

  | finishStageOne {xs} (r : Runtime initial credit initialΦ ε unused special classes xs) (input : List ℝ)
      (stage : r.prepared.state.base.table.stage = .one) (noSources : r.prepared.state.funding.available = ∅)
      (events : List (Action m)) (eventSpec : StageEvents (.stageTwo : Action m) events)
      (changed : Prepared initial (fun _ => 18 - 2 * ε) credit.first initialΦ ε classes.betaInitial unused special credit.sources xs)
      (packing : changed.state.base.physical.packing = r.prepared.state.base.physical.packing)
      (later : stageRank r.prepared.state.base.table.stage < stageRank changed.state.base.table.stage)
      (trace : ActionTrace initial (fun _ => 18 - 2 * ε) credit.first ε r.prepared.state r.prepared.firstUse
        [] events changed.state changed.firstUse)
      (next : Runtime initial credit initialΦ ε unused special classes xs) (update : Updated changed next.prepared) :
      AlgorithmStep initial credit initialΦ ε unused special classes r input next input


inductive AlgorithmRun {m : ℕ} (initial : Fin m → ℝ) (credit : InitialCredit m)
    (initialΦ ε : ℝ) (unused special : Finset (Fin m)) (classes : Classes m) :
    {xs ys : List ℝ} → Runtime initial credit initialΦ ε unused special classes xs → List ℝ →
      Runtime initial credit initialΦ ε unused special classes ys → List ℝ → Prop
  | refl {xs} (r : Runtime initial credit initialΦ ε unused special classes xs) (input : List ℝ) :
      AlgorithmRun initial credit initialΦ ε unused special classes r input r input
  | step {xs ys zs} {r : Runtime initial credit initialΦ ε unused special classes xs}
      {t : Runtime initial credit initialΦ ε unused special classes ys} {u : Runtime initial credit initialΦ ε unused special classes zs}
      {input middle rest}
      (first : AlgorithmStep initial credit initialΦ ε unused special classes r input t middle)
      (later : AlgorithmRun initial credit initialΦ ε unused special classes t middle u rest) :
      AlgorithmRun initial credit initialΦ ε unused special classes r input u rest

theorem AlgorithmStep.input_conserved {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest) :
    xs.reverse ++ input = ys.reverse ++ rest := by
  cases step with
  | pack => simp [List.reverse_cons, List.append_assoc]
  | stage | finishStageOne => rfl

theorem AlgorithmRun.input_conserved {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest) :
    xs.reverse ++ input = ys.reverse ++ rest := by
  induction run with
  | refl => rfl
  | step first later ih => exact first.input_conserved.trans ih

theorem stageRank_le (stage : FillUpStages.Stage) : stageRank stage ≤ 3 := by cases stage <;> decide

noncomputable def workLeft {m : ℕ} {ε initialΦ : ℝ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {unused special : Finset (Fin m)} {classes : Classes m} {xs : List ℝ}
    (r : Runtime initial credit initialΦ ε unused special classes xs) (input : List ℝ) : ℕ :=
  4 * input.length + (3 - stageRank r.prepared.state.base.table.stage)

theorem finish_from {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    {xs : List ℝ} (r : Runtime initial credit initialΦ ε unused special classes xs) (input : List ℝ)
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) (budget : input.sum ≤ r.prepared.state.base.physical.packing.Φ) :
    ∃ (ys : List ℝ) (next : Runtime initial credit initialΦ ε unused special classes ys) (rest : List ℝ),
      AlgorithmRun initial credit initialΦ ε unused special classes r input next rest ∧
      (rest = [] ∨ Exhausted classes next.prepared.state) ∧
      ¬(next.prepared.state.base.table.stage = .one ∧ next.prepared.state.funding.available = ∅) := by
  classical
  generalize equation : workLeft r input = n
  induction n using Nat.strong_induction_on generalizing xs r input with
  | ind n ih =>
    by_cases ended : r.prepared.state.base.table.stage = .one ∧ r.prepared.state.funding.available = ∅
    · have progress : Progress r.prepared 0 .stageTwo := ⟨ended.1, by rw [ended.2]; simp⟩
      obtain ⟨changed, events, eventSpec, packing, later, trace⟩ :=
        r.prepared.requested_stage assumptions.admissible .stageTwo rfl progress
      obtain ⟨next, update⟩ := assumptions.settle changed
      have nextBudget : input.sum ≤ next.prepared.state.base.physical.packing.Φ := by
        rw [update.1, packing]; exact budget
      have less : workLeft next input < n := by
        rw [← equation]
        have beforeRank := stageRank_le r.prepared.state.base.table.stage
        have afterRank := stageRank_le changed.state.base.table.stage
        have same : next.prepared.state.base.table.stage = changed.state.base.table.stage := congrArg FillUpStages.State.stage update.2.1
        simp only [workLeft, same]
        omega
      obtain ⟨ys, final, rest, run, terminal⟩ := ih (workLeft next input) less next input sizes nextBudget rfl
      exact ⟨ys, final, rest, .step (.finishStageOne r input ended.1 ended.2 events eventSpec changed packing later trace next update) run, terminal⟩
    cases input with
    | nil => exact ⟨xs, r, [], .refl r [], Or.inl rfl, ended⟩
    | cons x tail =>
      by_cases exhausted : Exhausted classes r.prepared.state
      · exact ⟨xs, r, x :: tail, .refl r _, Or.inr exhausted, ended⟩
      have size := sizes x (by simp)
      have tailSizes : ∀ y ∈ tail, 0 ≤ y ∧ y ≤ 12 := fun y hy => sizes y (List.mem_cons_of_mem x hy)
      have tailNonneg : 0 ≤ tail.sum := List.sum_nonneg (fun y hy => (tailSizes y hy).1)
      have within : x ≤ r.prepared.state.base.physical.packing.Φ := by rw [List.sum_cons] at budget; linarith
      let action := dispatch initial (fun _ => 18 - 2 * ε) classes r.prepared.state r.prepared.firstUse x
      have progress : Progress r.prepared x action := r.progress assumptions exhausted x size.1 within size.2
      cases packedBin : action.packedBin with
      | some b =>
        obtain ⟨packed, insertion, trace⟩ : ∃ packed : Prepared initial (fun _ => 18 - 2 * ε) credit.first initialΦ ε classes.betaInitial unused special credit.sources (x :: xs), packed.state.base.physical.packing =
            CreditedPacking.put r.prepared.state.base.physical.packing b x ∧
            ActionTrace initial (fun _ => 18 - 2 * ε) credit.first ε r.prepared.state r.prepared.firstUse
              [x] [action] packed.state packed.firstUse := by
          simpa only [Progress, packedBin] using progress
        obtain ⟨next, update⟩ := assumptions.settle packed
        have tailBudget : tail.sum ≤ next.prepared.state.base.physical.packing.Φ := by
          rw [update.1, insertion]
          change tail.sum ≤ r.prepared.state.base.physical.packing.Φ - x
          rw [List.sum_cons] at budget
          linarith
        have less : workLeft next tail < n := by
          rw [← equation]
          have beforeRank := stageRank_le r.prepared.state.base.table.stage
          have afterRank := stageRank_le next.prepared.state.base.table.stage
          simp only [workLeft, List.length_cons]
          omega
        obtain ⟨ys, final, rest, run, terminal⟩ := ih (workLeft next tail) less next tail tailSizes tailBudget rfl
        exact ⟨ys, final, rest, .step (.pack r x tail exhausted action b rfl packedBin packed insertion trace next update) run, terminal⟩
      | none =>
        obtain ⟨changed, events, eventSpec, packing, later, trace⟩ :=
          r.prepared.requested_stage assumptions.admissible action packedBin progress
        obtain ⟨next, update⟩ := assumptions.settle changed
        have nextBudget : (x :: tail).sum ≤ next.prepared.state.base.physical.packing.Φ := by
          rw [update.1, packing]; exact budget
        have less : workLeft next (x :: tail) < n := by
          rw [← equation]
          have beforeRank := stageRank_le r.prepared.state.base.table.stage
          have afterRank := stageRank_le changed.state.base.table.stage
          have same : next.prepared.state.base.table.stage = changed.state.base.table.stage := congrArg FillUpStages.State.stage update.2.1
          simp only [workLeft, same]
          omega
        obtain ⟨ys, final, rest, run, terminal⟩ := ih (workLeft next (x :: tail)) less next (x :: tail) sizes nextBudget rfl
        exact ⟨ys, final, rest, .step (.stage r x tail exhausted action rfl packedBin events eventSpec changed packing later trace next update) run, terminal⟩

end BinStretching.FillUpPolicy
