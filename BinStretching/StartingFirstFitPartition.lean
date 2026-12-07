module

public import BinStretching.StartingSubsetOrder

/-! # The First Fit good-situation partition of an actual starting state -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def firstFitEligible {m : ℕ} (ε : ℝ) (s : State m) : Finset (Fin m) :=
  Finset.univ.filter (fun b => s.assigned b ≤ 8 - 8 * ε)

noncomputable def firstFitIgnored {m : ℕ} (ε : ℝ) (s : State m) : Finset (Fin m) :=
  Finset.univ.filter (fun b => (s.tag b).completeBin = false ∧ 8 - 8 * ε < s.assigned b)

noncomputable def firstFitInitial {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (firstFitEligible ε s).card) : ℝ :=
  s.assigned (subsetIndex s.assigned (firstFitEligible ε s) i)

noncomputable def firstFitOther {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (firstFitIgnored ε s).card) : ℝ :=
  s.assigned (subsetIndex s.assigned (firstFitIgnored ε s) i)

theorem firstFitInitial_bounds {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (i : Fin (firstFitEligible ε s).card) :
    0 ≤ firstFitInitial ε s i ∧ firstFitInitial ε s i ≤ 8 - 8 * ε := by
  exact ⟨ready.account.1 _, (Finset.mem_filter.mp (subsetIndex_mem s.assigned _ i)).2⟩

theorem firstFitInitial_decreasing {m : ℕ} (ε : ℝ) (s : State m) : Antitone (firstFitInitial ε s) :=
  subsetIndex_decreasing s.assigned _

theorem firstFitOther_lower {m : ℕ} (ε : ℝ) (s : State m) (i : Fin (firstFitIgnored ε s).card) :
    8 - 8 * ε < firstFitOther ε s i := (Finset.mem_filter.mp (subsetIndex_mem s.assigned _ i)).2.2

theorem firstFit_partition_sets {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (heavy : ∀ b, (s.tag b).completeBin = true → 12 ≤ s.assigned b) :
    Disjoint (selected s.tag Tag.completeBin) (firstFitIgnored ε s) ∧
      Disjoint (selected s.tag Tag.completeBin ∪ firstFitIgnored ε s) (firstFitEligible ε s) ∧
      selected s.tag Tag.completeBin ∪ firstFitIgnored ε s ∪ firstFitEligible ε s = Finset.univ := by
  have high : ∀ b, (s.tag b).completeBin = true → 8 - 8 * ε < s.assigned b := by
    intro b complete; have bound := heavy b complete; linarith [hε.1]
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro b complete other
    have one : (s.tag b).completeBin = true := by simpa [selected] using complete
    have two := (Finset.mem_filter.mp other).2.1
    rw [one] at two; contradiction
  · apply Finset.disjoint_left.mpr
    intro b outside eligible
    have low := (Finset.mem_filter.mp eligible).2
    rcases Finset.mem_union.mp outside with complete | other
    · have tag : (s.tag b).completeBin = true := by simpa [selected] using complete
      exact not_lt_of_ge low (high b tag)
    · exact not_lt_of_ge low (Finset.mem_filter.mp other).2.2
  · ext b
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases complete : (s.tag b).completeBin = true
    · exact Or.inl (Or.inl (by simp [selected, complete]))
    · by_cases fits : s.assigned b ≤ 8 - 8 * ε
      · exact Or.inr (by simp [firstFitEligible, fits])
      · exact Or.inl (Or.inr (by simp [firstFitIgnored, Bool.eq_false_iff.mpr complete, lt_of_not_ge fits]))

theorem firstFit_partition_count {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (heavy : ∀ b, (s.tag b).completeBin = true → 12 ≤ s.assigned b) :
    m = count s.tag Tag.completeBin + (firstFitIgnored ε s).card + (firstFitEligible ε s).card := by
  have partition := firstFit_partition_sets hε heavy
  have cards := congrArg Finset.card partition.2.2
  rw [Finset.card_union_of_disjoint partition.2.1, Finset.card_union_of_disjoint partition.1,
    selected_card] at cards
  simpa only [Finset.card_univ, Fintype.card_fin] using cards.symm

theorem firstFit_partition_volume {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (heavy : ∀ b, (s.tag b).completeBin = true → 12 ≤ s.assigned b) :
    (∑ b, s.assigned b) = (∑ b ∈ selected s.tag Tag.completeBin, s.assigned b) +
      (∑ i, firstFitOther ε s i) + ∑ i, firstFitInitial ε s i := by
  have partition := firstFit_partition_sets hε heavy
  simp only [firstFitOther, firstFitInitial, sum_subsetIndex]
  rw [← Finset.sum_union partition.1, ← Finset.sum_union partition.2.1, partition.2.2]

theorem firstFitOther_exceptions {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (exactBins : ExactBins s) (middle : MiddleInvariant s.tag) :
    (Finset.univ.filter (fun i => firstFitOther ε s i ≤ 9 - ε)).card ≤ 2 := by
  have same := filter_card_subsetIndex s.assigned (firstFitIgnored ε s) (fun b => s.assigned b ≤ 9 - ε)
  change (Finset.univ.filter (fun i => (fun b => s.assigned b ≤ 9 - ε) (subsetIndex s.assigned (firstFitIgnored ε s) i))).card ≤ 2
  rw [same]
  have bound := firstFit_exception_card hε ready.contents middle s.assigned ready.upper
    (fun b exactTag => exactBins.assigned_eq_virtual b exactTag)
  simpa only [firstFitIgnored, Finset.filter_filter, and_assoc] using bound

theorem firstFitInitial_low_card {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε) :
    (lowBins ε (firstFitInitial ε s)).card =
      (Finset.univ.filter (fun b => s.assigned b ≤ 6 - 2 * ε)).card := by
  have same := filter_card_subsetIndex s.assigned (firstFitEligible ε s) (fun b => s.assigned b ≤ 6 - 2 * ε)
  rw [show (lowBins ε (firstFitInitial ε s)).card =
    (Finset.univ.filter (fun i => s.assigned (subsetIndex s.assigned (firstFitEligible ε s) i) ≤ 6 - 2 * ε)).card from rfl, same]
  congr 1
  ext b
  simp only [firstFitEligible, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact And.right
  · intro low; exact ⟨by linarith [hε.2], low⟩

theorem firstFitInitial_low_complement {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε) :
    (lowBins ε (firstFitInitial ε s)).card = m -
      (Finset.univ.filter (fun b => 6 - 2 * ε < s.assigned b)).card := by
  rw [firstFitInitial_low_card hε]
  have split := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun b => 6 - 2 * ε < s.assigned b)
  simp only [not_lt, Finset.card_univ, Fintype.card_fin] at split
  omega

end BinStretching.Starting
