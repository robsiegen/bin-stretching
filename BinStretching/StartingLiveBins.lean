module

public import BinStretching.StartingAssignedGeometry
public import BinStretching.StartingSubsetOrder
public import BinStretching.FillUpRestriction

/-! # The fill-up driver receives precisely the unfrozen starting bins -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
open FillUpPolicy
attribute [local instance] Classical.propDecidable

noncomputable def liveBins {m : ℕ} (ε : ℝ) (s : State m) : Finset (Fin m) :=
  Finset.univ.filter (fun b => s.tag (packingEquiv ε s b) ≠ .frozen)

@[simp] theorem mem_liveBins {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) :
    b ∈ liveBins ε s ↔ s.tag (packingEquiv ε s b) ≠ .frozen := by simp [liveBins]

/-- Restriction preserves the packing order; it does not sort bins again by load. -/
noncomputable def liveIndex {m : ℕ} (ε : ℝ) (s : State m) : Fin (liveBins ε s).card ↪o Fin m := by
  let f := subsetIndex (fun b : Fin m => -(b.val : ℝ)) (liveBins ε s)
  have injective : Function.Injective f := subsetIndex_injective _ _
  have mono : Monotone f := by
    intro a b order
    have h := subsetIndex_decreasing (fun b : Fin m => -(b.val : ℝ)) (liveBins ε s) order
    have val : ((f a).val : ℝ) ≤ ((f b).val : ℝ) := by dsimp [f]; linarith
    exact_mod_cast val
  refine { toFun := f, inj' := injective, map_rel_iff' := ?_ }
  intro a b
  constructor
  · intro h
    by_contra no
    have eq := injective (le_antisymm h (mono (le_of_lt (lt_of_not_ge no))))
    exact no (le_of_eq eq)
  · intro order; exact mono order

theorem liveIndex_active {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (liveBins ε s).card) :
    s.tag (packingEquiv ε s (liveIndex ε s i)) ≠ .frozen :=
  (mem_liveBins _ _ _).mp (subsetIndex_mem _ _ i)

theorem liveIndex_covers {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m)
    (active : s.tag (packingEquiv ε s b) ≠ .frozen) : ∃ i, liveIndex ε s i = b :=
  subsetIndex_surjective _ _ b ((mem_liveBins _ _ _).mpr active)

noncomputable def liveAddress {m : ℕ} (ε : ℝ) (s : State m) : Fin (liveBins ε s).card ↪ Fin m :=
  (liveIndex ε s).toEmbedding.trans (packingEquiv ε s).toEmbedding

theorem liveAddress_active {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (liveBins ε s).card) :
    s.tag (liveAddress ε s i) ≠ .frozen := liveIndex_active ε s i

theorem unused_live {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m)
    (member : b ∈ fillUpUnused ε s) : b ∈ liveBins ε s := by
  have tag : (s.tag (packingEquiv ε s b)).fillUpUnused = true := by
    simpa [fillUpUnused, unusedBins, selected] using member
  apply (mem_liveBins _ _ _).mpr
  intro frozen
  simp [frozen, Tag.fillUpUnused] at tag

noncomputable def liveUnused {m : ℕ} (ε : ℝ) (s : State m) : Finset (Fin (liveBins ε s).card) :=
  restrictSet (liveIndex ε s) (fillUpUnused ε s)

theorem liveUnused_card {m : ℕ} (ε : ℝ) (s : State m) :
    (liveUnused ε s).card = (fillUpUnused ε s).card := by
  apply card_restrictSet (liveIndex ε s).toEmbedding
  intro b member
  exact liveIndex_covers ε s b ((mem_liveBins _ _ _).mp (unused_live ε s b member))

noncomputable def liveClasses {m : ℕ} (ε : ℝ) (s : State m) : Classes (liveBins ε s).card :=
  restrictClasses (liveIndex ε s) (fillUpClasses ε s)

noncomputable def liveInitial {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (liveBins ε s).card) : ℝ :=
  s.assigned (liveAddress ε s i)

noncomputable def Result.liveCredit {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) : RuleOne.Controller.InitialCredit (liveBins ε result.final).card :=
  restrictCredit (liveIndex ε result.final) (result.orderedCredit hε)

noncomputable def Result.liveOrder {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) : RuleOne.Controller.InitialOrder (liveUnused ε result.final) :=
  FillUpPolicy.InitialOrder.restrict result.initialOrder (liveIndex ε result.final).toEmbedding

theorem Result.live_geometry {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) :
    Geometry ε (liveInitial ε result.final) (result.liveCredit hε).first
      (liveUnused ε result.final) (liveClasses ε result.final) := by
  have creditEq : (result.liveCredit hε).first = (result.orderedCredit hε).first ∘ liveIndex ε result.final := by
    funext i; exact restrictCredit_first _ _ _
  rw [creditEq]
  exact
    (result.assigned_geometry hε).restrict (liveIndex ε result.final)

theorem Result.live_capacity {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) :
    ∀ i, liveInitial ε result.final i ≤ 18 - 2 * ε :=
  fun i => result.active_capacity hε _ (liveAddress_active _ _ i)

theorem Result.live_physical_upper {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) :
    ∀ i, (result.final.physical (liveAddress ε result.final i)).sum ≤ liveInitial ε result.final i :=
  fun i => result.history.state.ready.account.2.2 _ (liveAddress_active _ _ i)

theorem Result.live_budget {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (trigger : Trigger ε result.final) :
    (12 * (m : ℝ) - result.consumed.sum) + (∑ i, (result.liveCredit hε).ignored i) ≤
      (((liveUnused ε result.final).card : ℝ) - 100 + 4) * (9 - ε) := by
  rw [liveUnused_card]
  have credit := restrictCredit_total_le (liveIndex ε result.final).toEmbedding (result.orderedCredit hε)
  change (∑ i, (restrictCredit (liveIndex ε result.final) (result.orderedCredit hε)).ignored i) ≤ _ at credit
  have budget := result.ordered_budget hε trigger
  change (12 * (m : ℝ) - result.consumed.sum) + (∑ i, (restrictCredit (liveIndex ε result.final) (result.orderedCredit hε)).ignored i) ≤ _
  linarith

theorem Result.live_empty_initial {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) : (liveClasses ε result.final).empty ⊆ liveUnused ε result.final := by
  intro i member
  exact (mem_restrictSet _ _ _).mpr (result.empty_initial ((mem_restrictSet _ _ _).mp member))


end BinStretching.Starting
