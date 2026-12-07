module

public import BinStretching.StartingCompleteLower

/-! # First Fit may use any sufficiently large set of heavy bins -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def firstFitIgnoredFor {m : ℕ} (ε : ℝ) (s : State m) (heavyBins : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun b => b ∉ heavyBins ∧ 8 - 8 * ε < s.assigned b)

noncomputable def firstFitOtherFor {m : ℕ} (ε : ℝ) (s : State m) (heavyBins : Finset (Fin m))
    (i : Fin (firstFitIgnoredFor ε s heavyBins).card) : ℝ :=
  s.assigned (subsetIndex s.assigned (firstFitIgnoredFor ε s heavyBins) i)

theorem firstFitFor_partition {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (heavyBins : Finset (Fin m)) (heavy : ∀ b ∈ heavyBins, 12 ≤ s.assigned b) :
    Disjoint heavyBins (firstFitIgnoredFor ε s heavyBins) ∧
      Disjoint (heavyBins ∪ firstFitIgnoredFor ε s heavyBins) (firstFitEligible ε s) ∧
      heavyBins ∪ firstFitIgnoredFor ε s heavyBins ∪ firstFitEligible ε s = Finset.univ := by
  have high : ∀ b ∈ heavyBins, 8 - 8 * ε < s.assigned b := by
    intro b member; have bound := heavy b member; linarith [hε.1]
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro b member other
    exact (Finset.mem_filter.mp other).2.1 member
  · apply Finset.disjoint_left.mpr
    intro b outside eligible
    have low := (Finset.mem_filter.mp eligible).2
    rcases Finset.mem_union.mp outside with member | other
    · exact not_lt_of_ge low (high b member)
    · exact not_lt_of_ge low (Finset.mem_filter.mp other).2.2
  · ext b
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases member : b ∈ heavyBins
    · exact Or.inl (Or.inl member)
    · by_cases fits : s.assigned b ≤ 8 - 8 * ε
      · exact Or.inr (by simp [firstFitEligible, fits])
      · exact Or.inl (Or.inr (by simp [firstFitIgnoredFor, member, lt_of_not_ge fits]))

theorem firstFitFor_count {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (heavyBins : Finset (Fin m)) (heavy : ∀ b ∈ heavyBins, 12 ≤ s.assigned b) :
    m = heavyBins.card + (firstFitIgnoredFor ε s heavyBins).card + (firstFitEligible ε s).card := by
  have partition := firstFitFor_partition hε heavyBins heavy
  have cards := congrArg Finset.card partition.2.2
  rw [Finset.card_union_of_disjoint partition.2.1, Finset.card_union_of_disjoint partition.1] at cards
  simpa only [Finset.card_univ, Fintype.card_fin] using cards.symm

theorem firstFitFor_volume {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (heavyBins : Finset (Fin m)) (heavy : ∀ b ∈ heavyBins, 12 ≤ s.assigned b) :
    (∑ b, s.assigned b) = (∑ b ∈ heavyBins, s.assigned b) +
      (∑ i, firstFitOtherFor ε s heavyBins i) + ∑ i, firstFitInitial ε s i := by
  have partition := firstFitFor_partition hε heavyBins heavy
  simp only [firstFitOtherFor, firstFitInitial, sum_subsetIndex]
  rw [← Finset.sum_union partition.1, ← Finset.sum_union partition.2.1, partition.2.2]

theorem Result.firstFitFor_exceptions {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (heavyBins : Finset (Fin m)) :
    (Finset.univ.filter (fun i => firstFitOtherFor ε result.final heavyBins i ≤ 9 - ε)).card ≤ 2 := by
  have same := filter_card_subsetIndex result.final.assigned (firstFitIgnoredFor ε result.final heavyBins)
    (fun b => result.final.assigned b ≤ 9 - ε)
  change (Finset.univ.filter (fun i => (fun b => result.final.assigned b ≤ 9 - ε)
    (subsetIndex result.final.assigned (firstFitIgnoredFor ε result.final heavyBins) i))).card ≤ 2
  rw [same]
  apply le_trans (Finset.card_le_card ?_) (result.global_firstFit_exceptions hε)
  intro b member
  simp only [firstFitIgnoredFor, Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
  exact ⟨member.1.2, member.2⟩

theorem Result.firstFitFor_continuation {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (future : List ℝ)
    (feasible : ListFeasible m (result.consumed ++ future)) (α : ℝ) (positive : 0 < α)
    (heavyBins : Finset (Fin m)) (heavy : ∀ b ∈ heavyBins, 12 ≤ result.final.assigned b)
    (average : (12 + α) * (heavyBins.card : ℝ) ≤ ∑ b ∈ heavyBins, result.final.assigned b)
    (threshold : (3 + ε) / (3 + ε + α) * (m : ℝ) + 4 ≤ heavyBins.card) :
    ∃ final,
      FirstFitRun (fun i => 18 - 2 * ε - firstFitInitial ε result.final i) (fun _ => []) future final := by
  have ready := result.history.state.ready
  have assigned : (∑ b, result.final.assigned b) = result.consumed.sum := by
    simpa only [List.sum_reverse] using ready.account.2.1.trans ready.physical.2.2
  have prefixVolume := assigned.symm.trans (firstFitFor_volume hε heavyBins heavy)
  have top := result.consumedResult.top_threat_assigned hε feasible.prefix
  rw [← firstFitInitial_low_complement hε] at top
  obtain ⟨final, run, _, _⟩ := firstFit_case hε α positive m heavyBins.card
    (firstFitFor_count hε heavyBins heavy) (∑ b ∈ heavyBins, result.final.assigned b) average
    (firstFitOtherFor ε result.final heavyBins)
    (fun i => (Finset.mem_filter.mp (subsetIndex_mem result.final.assigned _ i)).2.2)
    (result.firstFitFor_exceptions hε heavyBins) threshold
    (firstFitInitial ε result.final) (fun i => (firstFitInitial_bounds ready i).1)
    (fun i => (firstFitInitial_bounds ready i).2) (firstFitInitial_decreasing ε result.final)
    result.consumed future feasible prefixVolume top
  exact ⟨final, run⟩

end BinStretching.Starting
