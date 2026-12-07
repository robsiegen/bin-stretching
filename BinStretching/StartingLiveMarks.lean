module

public import BinStretching.StartingLiveLowBins
public import BinStretching.StartingMarkingOrder
public import BinStretching.StartingExecutionBudget

/-! # Usable initial marks in the concrete live packing order -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy
attribute [local instance] Classical.propDecidable

@[simp] theorem mem_liveClasses_marked {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (liveBins ε s).card) :
    i ∈ (liveClasses ε s).marked ↔ liveIndex ε s i ∈ (fillUpClasses ε s).marked :=
  mem_restrictSet _ _ _

noncomputable def liveUsableMarked {m : ℕ} (ε : ℝ) (s : State m) : Finset (Fin (liveBins ε s).card) :=
  (liveClasses ε s).marked ∩ (liveClasses ε s).lowKinds

theorem liveUsableMarked_initial {m : ℕ} (ε : ℝ) (s : State m) :
    liveUsableMarked ε s ⊆ liveUnused ε s :=
  Finset.inter_subset_right.trans (liveLowKinds_initial ε s)

theorem liveUsableMarked_disjoint_empty {m : ℕ} (ε : ℝ) (s : State m) :
    Disjoint (liveUsableMarked ε s) (liveClasses ε s).empty := by
  apply Finset.disjoint_left.mpr
  intro i low empty
  exact liveLowKinds_not_empty ε s i (Finset.mem_inter.mp low).2 empty

theorem liveMarked_low_level {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (i : Fin (liveBins ε s).card)
    (marked : i ∈ (liveClasses ε s).marked) (low : i ∈ (liveClasses ε s).lowKinds) :
    (liveClasses ε s).accounting i ≤ (liveClasses ε s).betaInitial := by
  have member := (mem_liveClasses_marked _ _ _).mp marked
  have nonempty : (fillUpClasses ε s).marked.Nonempty := ⟨liveIndex ε s i, member⟩
  change accountingLevel ε s (liveAddress ε s i) ≤
    markedBeta ε (fun b => accountingLevel ε s (packingEquiv ε s b)) (fillUpClasses ε s).marked
  rw [markedBeta_nonempty _ _ _ nonempty]
  apply le_min
  · exact accountingLevel_lowStart_bound ready hε _ ((mem_liveClasses_lowKinds _ _ _).mp low)
  · exact Finset.le_sup' (fun b => accountingLevel ε s (packingEquiv ε s b)) member

theorem liveUsableMarked_beyond {m : ℕ} (ε : ℝ) (s : State m)
    (barrier : Fin (liveBins ε s).card) (kind : barrier ∈ (liveClasses ε s).lowKinds)
    (unmarked : barrier ∉ (liveClasses ε s).marked) :
    ∀ b ∈ liveUsableMarked ε s, barrier < b := by
  have low := (mem_liveClasses_lowKinds _ _ _).mp kind
  have regular : (s.tag (liveAddress ε s barrier)).regular = true := by
    cases tag : s.tag (liveAddress ε s barrier) <;> simp_all [Tag.lowStart, Tag.regular]
  intro b member
  obtain ⟨marked, bLow⟩ := Finset.mem_inter.mp member
  have different : barrier ≠ b := by intro same; exact unmarked (same ▸ marked)
  have order := unmarked_before_marked ε s (liveIndex ε s barrier) (liveIndex ε s b) regular
    ((mem_liveClasses_marked _ _ _).not.mp unmarked) ((mem_liveClasses_marked _ _ _).mp marked)
  by_contra no
  have packing := sortedEquiv_decreasing (packingScore ε s) (liveIndex ε s b) (liveIndex ε s barrier)
    ((liveIndex ε s).monotone (le_of_not_gt no))
  rcases order with strict | ⟨_, indices⟩
  · change accountingScore ε s (liveAddress ε s b) < accountingScore ε s (liveAddress ε s barrier) at strict
    rw [accountingScore_lowStart ε s _ low,
      accountingScore_lowStart ε s _ ((mem_liveClasses_lowKinds _ _ _).mp bLow)] at strict
    exact (not_lt_of_ge packing) strict
  · have forward : barrier ≤ b := (liveIndex ε s).le_iff_le.mp indices
    exact different (le_antisymm forward (le_of_not_gt no))

theorem live_tag_card {m : ℕ} (ε : ℝ) (s : State m) (tag : Tag) (active : tag ≠ .frozen) :
    (restrictSet (liveAddress ε s) (selected s.tag (· == tag))).card = tagCount s.tag tag := by
  rw [card_restrictSet (liveAddress ε s)]
  · exact selected_card _ _
  · intro b member
    apply liveAddress_covers
    have same : s.tag b = tag := by simpa [selected] using member
    simpa only [same] using active

theorem Result.liveUsableMarked_coverage {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε)
    (barrier : Fin (liveBins ε result.final).card) (kind : barrier ∈ (liveClasses ε result.final).lowKinds)
    (unmarked : barrier ∉ (liveClasses ε result.final).marked) :
    (liveClasses ε result.final).marked.card ≤ (liveUsableMarked ε result.final).card +
      (result.liveCredit hε).sources.card + 15 := by
  let sources := restrictSet (liveAddress ε result.final) (selected result.final.tag (· == Tag.quarterOneFive))
  let exceptions := restrictSet (liveAddress ε result.final) (selected result.final.tag (· == Tag.quarterBig))
  have subset : (liveClasses ε result.final).marked ⊆ liveUsableMarked ε result.final ∪ sources ∪ exceptions := by
    intro b marked
    have classification := marked_classification_of_low_unmarked result.history.state.ready hε
      (liveIndex ε result.final barrier) (liveIndex ε result.final b)
      ((mem_liveClasses_lowKinds _ _ _).mp kind)
      ((mem_liveClasses_marked _ _ _).not.mp unmarked) ((mem_liveClasses_marked _ _ _).mp marked)
    change result.final.tag (liveAddress ε result.final b) = .small ∨
      (result.final.tag (liveAddress ε result.final b)).q1 = true at classification
    have choices : (result.final.tag (liveAddress ε result.final b)).lowStart = true ∨
        result.final.tag (liveAddress ε result.final b) = .quarterOneFive ∨
        result.final.tag (liveAddress ε result.final b) = .quarterBig := by
      cases tag : result.final.tag (liveAddress ε result.final b) <;> simp_all [Tag.lowStart, Tag.q1]
    rcases choices with low | source | exception
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨marked, (mem_liveClasses_lowKinds _ _ _).mpr low⟩))
    · apply Finset.mem_union_left _ (Finset.mem_union_right _ _)
      simpa [sources, selected] using source
    · apply Finset.mem_union_right _
      simpa [exceptions, selected] using exception
  have bound := Finset.card_le_card subset
  have outer := Finset.card_union_le (liveUsableMarked ε result.final ∪ sources) exceptions
  have inner := Finset.card_union_le (liveUsableMarked ε result.final) sources
  have sourceCount : sources.card = (result.liveCredit hε).sources.card := by
    rw [result.live_source_count hε]
    exact live_tag_card _ _ _ (by decide)
  have exceptionCount : exceptions.card ≤ 15 := by
    rw [show exceptions.card = tagCount result.final.tag .quarterBig from live_tag_card _ _ _ (by decide)]
    exact result.quarterBig_bound
  omega

end BinStretching.Starting
