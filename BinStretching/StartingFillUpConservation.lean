module

public import BinStretching.StartingLiveBins

/-! # Removing frozen indices loses neither credit nor marked regular bins -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
open FillUpPolicy

theorem Result.orderedCredit_frozen_zero {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (b : Fin m)
    (frozen : result.final.tag (packingEquiv ε result.final b) = .frozen) :
    (result.orderedCredit hε).ignored b = 0 := by
  simp [Result.orderedCredit, reindexCredit, Result.credit, initialCredit, ignoredBin, countedBin, frozen]

theorem Result.liveCredit_total {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) :
    (∑ i, (result.liveCredit hε).ignored i) = ∑ b, (result.orderedCredit hε).ignored b := by
  change (∑ i, (result.orderedCredit hε).ignored
    (subsetIndex (fun b : Fin m => -(b.val : ℝ)) (liveBins ε result.final) i)) = _
  rw [sum_subsetIndex]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ excluded
  exact result.orderedCredit_frozen_zero hε b (by simpa only [mem_liveBins, not_not] using excluded)

theorem liveIndex_covers_regular {m : ℕ} {ε : ℝ} {s : State m} (b : Fin m)
    (regular : (s.tag (packingEquiv ε s b)).regular = true) : ∃ i, liveIndex ε s i = b := by
  apply liveIndex_covers
  intro frozen
  simp [frozen, Tag.regular] at regular

theorem liveClasses_marked_card {m : ℕ} (ε : ℝ) (s : State m) :
    (liveClasses ε s).marked.card = (fillUpClasses ε s).marked.card := by
  apply card_restrictSet (liveIndex ε s).toEmbedding
  intro b marked
  have member : b ∈ orderedAccounting ε s :=
    List.mem_of_mem_drop ((markRightmost_spec _ _ _).mp marked)
  exact liveIndex_covers_regular b ((orderedAccounting_mem _ _ _).mp member)

theorem liveClasses_pairs_card {m : ℕ} (ε : ℝ) (s : State m) :
    (liveClasses ε s).pairs.card = (fillUpClasses ε s).pairs.card := by
  apply card_restrictSet (liveIndex ε s).toEmbedding
  intro b member
  have tag : s.tag (packingEquiv ε s b) = .quarterTwo := by
    simpa [fillUpClasses, FillUpPolicy.Classes.fromAccountingOrder, selected] using member
  exact liveIndex_covers ε s b (by simp [tag])

theorem Result.liveClasses_empty_card {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) :
    (liveClasses ε result.final).empty.card = (fillUpClasses ε result.final).empty.card := by
  apply card_restrictSet (liveIndex ε result.final).toEmbedding
  intro b member
  exact liveIndex_covers ε result.final b
    ((mem_liveBins _ _ _).mp (unused_live ε result.final b (result.empty_initial member)))

theorem Result.liveCredit_sources_card {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) :
    (result.liveCredit hε).sources.card = (result.orderedCredit hε).sources.card := by
  apply card_restrictSet (liveIndex ε result.final).toEmbedding
  intro b member
  have tag : result.final.tag (packingEquiv ε result.final b) = .quarterOneFive := by
    simpa [Result.orderedCredit, reindexCredit, Result.credit, initialCredit, selected] using member
  exact liveIndex_covers ε result.final b (by simp [tag])

end BinStretching.Starting
