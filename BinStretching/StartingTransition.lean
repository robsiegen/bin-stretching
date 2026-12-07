module

public import BinStretching.StartingGeometryFacts

/-! # The starting phase supplies the fill-up geometry and volume budget

Indices are changed once, at the transition. Physical contents and credit
are pulled back along the same permutation. The accounting order includes
removed regular bins and breaks equal accounting levels by packing order.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

def pullBins {m : ℕ} (e : Fin m ≃ Fin m) (bins : Finset (Fin m)) : Finset (Fin m) :=
  bins.map e.symm.toEmbedding

@[simp] theorem mem_pullBins {m : ℕ} (e : Fin m ≃ Fin m) (bins : Finset (Fin m)) (b : Fin m) :
    b ∈ pullBins e bins ↔ e b ∈ bins := by simp [pullBins]

@[simp] theorem card_pullBins {m : ℕ} (e : Fin m ≃ Fin m) (bins : Finset (Fin m)) :
    (pullBins e bins).card = bins.card := Finset.card_map _

noncomputable def reindexCredit {m : ℕ} (e : Fin m ≃ Fin m) (credit : RuleOne.Controller.InitialCredit m) :
    RuleOne.Controller.InitialCredit m where
  ignored b := credit.ignored (e b)
  firstUse := pullBins e credit.firstUse
  sources := pullBins e credit.sources
  nonneg b := credit.nonneg (e b)
  separate := by
    apply Finset.disjoint_left.mpr
    intro b first source
    exact Finset.disjoint_left.mp credit.separate ((mem_pullBins _ _ _).mp first) ((mem_pullBins _ _ _).mp source)
  unit b member := credit.unit (e b) ((mem_pullBins _ _ _).mp member)

@[simp] theorem reindexCredit_first {m : ℕ} (e : Fin m ≃ Fin m) (credit : RuleOne.Controller.InitialCredit m) (b : Fin m) :
    (reindexCredit e credit).first b = credit.first (e b) := by
  simp [RuleOne.Controller.InitialCredit.first, reindexCredit]

theorem reindexCredit_total {m : ℕ} (e : Fin m ≃ Fin m) (credit : RuleOne.Controller.InitialCredit m) :
    (∑ b, (reindexCredit e credit).ignored b) = ∑ b, credit.ignored b := e.sum_comp credit.ignored

noncomputable def packingEquiv {m : ℕ} (ε : ℝ) (s : State m) : Fin m ≃ Fin m :=
  sortedEquiv (packingScore ε s)

noncomputable def orderedAccounting {m : ℕ} (ε : ℝ) (s : State m) : List (Fin m) :=
  (sortedBins (fun b => accountingScore ε s (packingEquiv ε s b))).filter
    (fun b => (s.tag (packingEquiv ε s b)).regular)

noncomputable def fillUpClasses {m : ℕ} (ε : ℝ) (s : State m) : FillUpPolicy.Classes m :=
  FillUpPolicy.Classes.fromAccountingOrder ε
    (pullBins (packingEquiv ε s) (selected s.tag (· == Tag.quarterTwo)))
    (pullBins (packingEquiv ε s) (selected s.tag Tag.lowStart))
    (pullBins (packingEquiv ε s) (selected s.tag (· == Tag.empty)))
    (fun b => accountingLevel ε s (packingEquiv ε s b)) (orderedAccounting ε s)

noncomputable def fillUpUnused {m : ℕ} (ε : ℝ) (s : State m) : Finset (Fin m) :=
  pullBins (packingEquiv ε s) (unusedBins s)

noncomputable def fillUpInitial {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : ℝ :=
  (s.physical (packingEquiv ε s b)).sum

theorem fillUp_geometry {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (exactBins : ExactBins s) (hε : Admissible ε) (quarterExceptions : Finset (Fin m)) :
    FillUpPolicy.Geometry ε (fillUpInitial ε s)
      (reindexCredit (packingEquiv ε s) (initialCredit ready exactBins hε quarterExceptions)).first
      (fillUpUnused ε s) (fillUpClasses ε s) := by
  have unused (b : Fin m) (member : b ∈ fillUpUnused ε s) : (s.tag (packingEquiv ε s b)).fillUpUnused = true := by
    simpa [fillUpUnused, unusedBins, selected] using member
  have pair (b : Fin m) : b ∈ (fillUpClasses ε s).pairs ↔ s.tag (packingEquiv ε s b) = .quarterTwo := by
    simp [fillUpClasses, FillUpPolicy.Classes.fromAccountingOrder, selected]
  have empty (b : Fin m) : b ∈ (fillUpClasses ε s).empty ↔ s.tag (packingEquiv ε s b) = .empty := by
    simp [fillUpClasses, FillUpPolicy.Classes.fromAccountingOrder, selected]
  constructor
  · intro b; exact ready.physical_nonneg _
  · exact RuleOne.Controller.InitialCredit.first_nonneg _
  · intro b member; exact (unused_physical_bounds ready exactBins hε _ (unused b member)).1
  · intro b member
    rw [reindexCredit_first]
    by_cases isPair : s.tag (packingEquiv ε s b) = .quarterTwo
    · exact (initialCredit_first_pair ready exactBins hε quarterExceptions _ isPair).le
    · have zero : (initialCredit ready exactBins hε quarterExceptions).first (packingEquiv ε s b) = 0 := by
        simp [RuleOne.Controller.InitialCredit.first, initialCredit, selected, isPair]
      rw [zero, sub_zero]
      exact (unused_physical_bounds ready exactBins hε _ (unused b member)).2 isPair
  · intro b member notPair
    exact (unused_physical_bounds ready exactBins hε _ (unused b member)).2 (fun eq => notPair ((pair b).mpr eq))
  · intro b member; exact empty_physical ready exactBins _ ((empty b).mp member)
  · apply Finset.disjoint_left.mpr
    intro b he hp
    have first := (empty b).mp he
    have second := (pair b).mp hp
    rw [first] at second; contradiction
  · intro b member
    apply accountingLevel_physical ready exactBins
    simpa [fillUpClasses, FillUpPolicy.Classes.fromAccountingOrder, selected] using member
  · exact FillUpPolicy.fromAccountingOrder_beta_bound hε _ _ _ _ _
  · intro a ha b hb order
    exact packingScore_clipped_order ready exactBins hε _ _ (unused a ha) (unused b hb)
      (sortedEquiv_decreasing (packingScore ε s) a b order)
  · intro a _ha he b hb order
    apply (empty b).mpr
    exact packingScore_empty_suffix ready hε _ _ ((empty a).mp he) (unused b hb)
      (sortedEquiv_decreasing (packingScore ε s) a b order)

theorem orderedAccounting_nodup {m : ℕ} (ε : ℝ) (s : State m) : (orderedAccounting ε s).Nodup :=
  (sortedBins_nodup _).filter _

theorem orderedAccounting_mem {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) :
    b ∈ orderedAccounting ε s ↔ (s.tag (packingEquiv ε s b)).regular = true := by
  simp [orderedAccounting, sortedBins_mem]

noncomputable def Result.orderedCredit {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) (hε : Admissible ε) :
    RuleOne.Controller.InitialCredit m := reindexCredit (packingEquiv ε result.final) (result.credit hε)

theorem Result.geometry {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) (hε : Admissible ε) :
    FillUpPolicy.Geometry ε (fillUpInitial ε result.final) (result.orderedCredit hε).first
      (fillUpUnused ε result.final) (fillUpClasses ε result.final) :=
  fillUp_geometry result.history.state.ready result.exactBins hε _

theorem Result.ordered_budget {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) (trigger : Trigger ε result.final) :
    (12 * (m : ℝ) - result.consumed.sum) + (∑ b, (result.orderedCredit hε).ignored b) ≤
      (((fillUpUnused ε result.final).card : ℝ) - 100 + 4) * (9 - ε) := by
  simpa only [Result.orderedCredit, reindexCredit_total, fillUpUnused, card_pullBins] using result.transition_budget hε trigger


end BinStretching.Starting
