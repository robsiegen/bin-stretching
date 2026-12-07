module

public import BinStretching.StartingTransitionLevels

/-! # The initial marks are low when the initial beta parameter is low -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy
attribute [local instance] Classical.propDecidable

theorem orderedAccounting_length {m : ℕ} (ε : ℝ) (s : State m) :
    (orderedAccounting ε s).length = count s.tag Tag.regular := by
  have sets : (orderedAccounting ε s).toFinset =
      pullBins (packingEquiv ε s) (selected s.tag Tag.regular) := by
    ext b
    simp only [List.mem_toFinset, orderedAccounting_mem, mem_pullBins, selected, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [← List.toFinset_card_of_nodup (orderedAccounting_nodup ε s), sets, card_pullBins]
  exact selected_card _ _

theorem fillUpClasses_empty_count {m : ℕ} (ε : ℝ) (s : State m) :
    (fillUpClasses ε s).empty.card = tagCount s.tag .empty := by
  change (pullBins (packingEquiv ε s) (selected s.tag (· == Tag.empty))).card = _
  rw [card_pullBins]
  exact selected_card _ _

theorem fillUpClasses_marked_count {m : ℕ} (ε : ℝ) (s : State m) :
    (fillUpClasses ε s).marked.card = min (tagCount s.tag .empty) (count s.tag Tag.regular) := by
  change (markRightmost (fillUpClasses ε s).empty.card (orderedAccounting ε s)).card = _
  rw [markRightmost_card _ _ (orderedAccounting_nodup ε s),
    fillUpClasses_empty_count, orderedAccounting_length]

theorem marked_lowLevel {m : ℕ} {ε : ℝ} (s : State m) (hε : Admissible ε)
    (lowBeta : (fillUpClasses ε s).betaInitial ≤ (9 - ε) / 2) :
    (fillUpClasses ε s).marked ⊆ pullBins (packingEquiv ε s) (lowLevelBins ε s) := by
  intro b member
  have regular := (orderedAccounting_mem ε s b).mp
    (List.mem_of_mem_drop ((markRightmost_spec _ _ _).mp member))
  have nonempty : (fillUpClasses ε s).marked.Nonempty := ⟨b, member⟩
  change markedBeta ε (fun b => accountingLevel ε s (packingEquiv ε s b))
    (fillUpClasses ε s).marked ≤ (9 - ε) / 2 at lowBeta
  rw [markedBeta_nonempty _ _ _ nonempty] at lowBeta
  have maximum : ((fillUpClasses ε s).marked.sup' nonempty
      (fun b => accountingLevel ε s (packingEquiv ε s b))) ≤ (9 - ε) / 2 := by
    rcases (min_le_iff).mp lowBeta with impossible | bound
    · linarith [hε.2]
    · exact bound
  apply (mem_pullBins _ _ _).mpr
  exact (mem_lowLevelBins _ _ _).mpr ⟨regular, (Finset.le_sup' _ member).trans maximum⟩

theorem lowLevel_count_of_lowBeta {m : ℕ} {ε : ℝ} (s : State m) (hε : Admissible ε)
    (lowBeta : (fillUpClasses ε s).betaInitial ≤ (9 - ε) / 2) :
    min (tagCount s.tag .empty) (count s.tag Tag.regular) ≤ (lowLevelBins ε s).card := by
  have bound := Finset.card_le_card (marked_lowLevel s hε lowBeta)
  simpa only [fillUpClasses_marked_count, card_pullBins] using bound

theorem empty_le_lowLevel_of_lowBeta {m : ℕ} {ε : ℝ} (s : State m) (hε : Admissible ε)
    (lowBeta : (fillUpClasses ε s).betaInitial ≤ (9 - ε) / 2)
    (enough : tagCount s.tag .empty ≤ count s.tag Tag.regular) :
    tagCount s.tag .empty ≤ (lowLevelBins ε s).card := by
  simpa only [min_eq_left enough] using lowLevel_count_of_lowBeta s hε lowBeta

end BinStretching.Starting
