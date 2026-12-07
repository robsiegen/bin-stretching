module

public import BinStretching.StartingLowPartition
public import BinStretching.StartingFillUpConservation

/-! # Usable initial low bins in the actual unfrozen packing order -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy
attribute [local instance] Classical.propDecidable

@[simp] theorem mem_liveClasses_lowKinds {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (liveBins ε s).card) :
    i ∈ (liveClasses ε s).lowKinds ↔ (s.tag (liveAddress ε s i)).lowStart = true := by
  simp [liveClasses, restrictClasses, fillUpClasses, Classes.fromAccountingOrder,
    selected, liveAddress]

@[simp] theorem mem_liveClasses_empty {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (liveBins ε s).card) :
    i ∈ (liveClasses ε s).empty ↔ s.tag (liveAddress ε s i) = .empty := by
  simp [liveClasses, restrictClasses, fillUpClasses, Classes.fromAccountingOrder,
    selected, liveAddress]

@[simp] theorem mem_liveClasses_pairs {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (liveBins ε s).card) :
    i ∈ (liveClasses ε s).pairs ↔ s.tag (liveAddress ε s i) = .quarterTwo := by
  simp [liveClasses, restrictClasses, fillUpClasses, Classes.fromAccountingOrder,
    selected, liveAddress]

@[simp] theorem liveClasses_accounting {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (liveBins ε s).card) :
    (liveClasses ε s).accounting i = accountingLevel ε s (liveAddress ε s i) := rfl

@[simp] theorem liveClasses_betaInitial {m : ℕ} (ε : ℝ) (s : State m) :
    (liveClasses ε s).betaInitial = (fillUpClasses ε s).betaInitial := rfl

theorem liveAddress_covers {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m)
    (active : s.tag b ≠ .frozen) : ∃ i, liveAddress ε s i = b := by
  obtain ⟨i, found⟩ := liveIndex_covers ε s ((packingEquiv ε s).symm b) (by simpa using active)
  refine ⟨i, ?_⟩
  change packingEquiv ε s (liveIndex ε s i) = b
  rw [found, Equiv.apply_symm_apply]

noncomputable def liveUsableLow {m : ℕ} (ε : ℝ) (s : State m) : Finset (Fin (liveBins ε s).card) :=
  (liveClasses ε s).lowKinds.filter (fun i => (liveClasses ε s).accounting i ≤ (9 - ε) / 2)

@[simp] theorem mem_liveUsableLow {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (liveBins ε s).card) :
    i ∈ liveUsableLow ε s ↔ (s.tag (liveAddress ε s i)).lowStart = true ∧
      accountingLevel ε s (liveAddress ε s i) ≤ (9 - ε) / 2 := by
  unfold liveUsableLow
  rw [Finset.mem_filter, mem_liveClasses_lowKinds, liveClasses_accounting]

theorem liveUsableLow_card {m : ℕ} (ε : ℝ) (s : State m) :
    (liveUsableLow ε s).card = (lowLevelBins ε s ∩ selected s.tag Tag.lowStart).card := by
  have sets : liveUsableLow ε s = restrictSet (liveAddress ε s) (lowLevelBins ε s ∩ selected s.tag Tag.lowStart) := by
    ext i
    simp only [mem_liveUsableLow, mem_restrictSet, Finset.mem_inter, mem_lowLevelBins,
      selected, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨kind, level⟩
      refine ⟨⟨?_, level⟩, kind⟩
      cases tag : s.tag (liveAddress ε s i) <;> simp_all [Tag.lowStart, Tag.regular]
    · rintro ⟨⟨_, level⟩, kind⟩; exact ⟨kind, level⟩
  rw [sets]
  apply card_restrictSet (liveAddress ε s)
  intro b member
  have kind := (Finset.mem_filter.mp (Finset.mem_inter.mp member).2).2
  apply liveAddress_covers
  intro frozen
  simp [frozen, Tag.lowStart] at kind

theorem liveLowKinds_initial {m : ℕ} (ε : ℝ) (s : State m) :
    (liveClasses ε s).lowKinds ⊆ liveUnused ε s := by
  intro i low
  have kind := (mem_liveClasses_lowKinds _ _ _).mp low
  change i ∈ restrictSet (liveIndex ε s) (pullBins (packingEquiv ε s) (unusedBins s))
  simp only [mem_restrictSet, mem_pullBins]
  change liveAddress ε s i ∈ unusedBins s
  simp only [unusedBins, selected, Finset.mem_filter, Finset.mem_univ, true_and]
  cases tag : s.tag (liveAddress ε s i) <;> simp_all [Tag.lowStart, Tag.fillUpUnused]

theorem liveUsableLow_initial {m : ℕ} (ε : ℝ) (s : State m) :
    liveUsableLow ε s ⊆ liveUnused ε s :=
  (Finset.filter_subset _ _).trans (liveLowKinds_initial ε s)

theorem liveLowKinds_not_pair {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (liveBins ε s).card)
    (low : i ∈ (liveClasses ε s).lowKinds) : i ∉ (liveClasses ε s).pairs := by
  have kind := (mem_liveClasses_lowKinds _ _ _).mp low
  intro pair
  have tag := (mem_liveClasses_pairs _ _ _).mp pair
  simp [tag, Tag.lowStart] at kind

theorem liveLowKinds_not_empty {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (liveBins ε s).card)
    (low : i ∈ (liveClasses ε s).lowKinds) : i ∉ (liveClasses ε s).empty := by
  have kind := (mem_liveClasses_lowKinds _ _ _).mp low
  intro empty
  have tag := (mem_liveClasses_empty _ _ _).mp empty
  simp [tag, Tag.lowStart] at kind

theorem liveUsableLow_disjoint_empty {m : ℕ} (ε : ℝ) (s : State m) :
    Disjoint (liveUsableLow ε s) (liveClasses ε s).empty := by
  apply Finset.disjoint_left.mpr
  intro i low empty
  exact liveLowKinds_not_empty ε s i (Finset.mem_filter.mp low).1 empty

theorem Result.liveUsableLow_coverage {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) :
    (lowLevelBins ε result.final).card ≤ (liveUsableLow ε result.final).card +
      (result.liveCredit hε).sources.card + 15 := by
  rw [liveUsableLow_card, result.liveCredit_sources_card]
  have sources : (result.orderedCredit hε).sources.card = tagCount result.final.tag .quarterOneFive := by
    change (pullBins (packingEquiv ε result.final) (selected result.final.tag (· == Tag.quarterOneFive))).card = _
    rw [card_pullBins]
    exact selected_card _ _
  rw [sources]
  exact result.lowLevel_initial_coverage hε

/-- A surviving eligible-class bin above the low threshold precedes every usable low bin. -/
theorem Result.liveUsableLow_beyond {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε)
    (barrier : Fin (liveBins ε result.final).card)
    (kind : barrier ∈ (liveClasses ε result.final).lowKinds)
    (high : (9 - ε) / 2 < (liveClasses ε result.final).accounting barrier) :
    ∀ b ∈ liveUsableLow ε result.final, barrier < b := by
  have barrierKind := (mem_liveClasses_lowKinds _ _ _).mp kind
  have small : result.final.tag (liveAddress ε result.final barrier) = .small := by
    have choices : result.final.tag (liveAddress ε result.final barrier) = .small ∨
        result.final.tag (liveAddress ε result.final barrier) = .quarterOne := by
      cases tag : result.final.tag (liveAddress ε result.final barrier) <;> simp_all [Tag.lowStart]
    rcases choices with small | single
    · exact small
    · have bound := accountingLevel_single result.history.state.ready (liveAddress ε result.final barrier)
        (by simp [single, Tag.q1])
      change (9 - ε) / 2 < accountingLevel ε result.final (liveAddress ε result.final barrier) at high
      linarith [bound.2.2, hε.1]
  intro b low
  obtain ⟨lowKind, level⟩ := (mem_liveUsableLow _ _ _).mp low
  by_contra no
  have order := sortedEquiv_decreasing (packingScore ε result.final)
    (liveIndex ε result.final b) (liveIndex ε result.final barrier)
    ((liveIndex ε result.final).monotone (le_of_not_gt no))
  change packingScore ε result.final (liveAddress ε result.final barrier) ≤
    packingScore ε result.final (liveAddress ε result.final b) at order
  change (9 - ε) / 2 < accountingLevel ε result.final (liveAddress ε result.final barrier) at high
  cases tag : result.final.tag (liveAddress ε result.final b) <;> simp only [tag, Tag.lowStart] at lowKind
  all_goals try contradiction
  all_goals simp only [packingScore, small, tag] at order
  all_goals linarith

end BinStretching.Starting
