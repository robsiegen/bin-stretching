module

public import BinStretching.StartingCountingBudget

/-! # The initial low bins consist of usable bins and Stage-1 credit sources

Single-quarter-five bins need not be bounded in number: they supply
Stage-1 credits. Only the quarter-big remainder is a constant exception.
-/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

theorem lowLevel_classification {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (b : Fin m) (low : b ∈ lowLevelBins ε s) :
    s.tag b = .small ∨ (s.tag b).q1 = true := by
  obtain ⟨regular, level⟩ := (mem_lowLevelBins _ _ _).mp low
  cases tag : s.tag b
  all_goals simp only [tag, Tag.regular, Tag.q1] at regular ⊢
  all_goals try contradiction
  all_goals simp
  all_goals simp only [accountingLevel, tag] at level
  all_goals linarith [hε.1, hε.2]

theorem lowLevel_partition {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε) :
    lowLevelBins ε s ⊆
      (lowLevelBins ε s ∩ selected s.tag Tag.lowStart) ∪
      selected s.tag (· == Tag.quarterOneFive) ∪ selected s.tag (· == Tag.quarterBig) := by
  intro b low
  have kind := lowLevel_classification hε b low
  have classification : (s.tag b).lowStart = true ∨ s.tag b = .quarterOneFive ∨ s.tag b = .quarterBig := by
    cases tag : s.tag b <;> simp_all [Tag.q1, Tag.lowStart]
  rcases classification with usable | source | exception
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_inter.mpr ⟨low, Finset.mem_filter.mpr ⟨Finset.mem_univ _, usable⟩⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [source]⟩))
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [exception]⟩)

theorem Result.lowLevel_initial_coverage {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) :
    (lowLevelBins ε result.final).card ≤
      (lowLevelBins ε result.final ∩ selected result.final.tag Tag.lowStart).card +
      tagCount result.final.tag .quarterOneFive + 15 := by
  have bound := Finset.card_le_card (lowLevel_partition (s := result.final) hε)
  have outer := Finset.card_union_le
    ((lowLevelBins ε result.final ∩ selected result.final.tag Tag.lowStart) ∪
      selected result.final.tag (· == Tag.quarterOneFive)) (selected result.final.tag (· == Tag.quarterBig))
  have inner := Finset.card_union_le (lowLevelBins ε result.final ∩ selected result.final.tag Tag.lowStart)
    (selected result.final.tag (· == Tag.quarterOneFive))
  simp only [selected_card] at outer inner
  have exceptions := result.quarterBig_bound
  change tagCount result.final.tag .quarterBig ≤ 15 at exceptions
  change _ ≤ _ + count result.final.tag (· == Tag.quarterBig) at outer
  change _ ≤ _ + count result.final.tag (· == Tag.quarterOneFive) at inner
  unfold tagCount at exceptions ⊢
  omega

end BinStretching.Starting
