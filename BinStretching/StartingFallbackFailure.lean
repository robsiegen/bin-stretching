module

public import BinStretching.StartingFallbackFirstFit

/-! # A failed fallback can only be a large item opposite a surviving half bin -/

@[expose] public section

namespace BinStretching.Starting.Fallback

open scoped BigOperators

theorem Core.half_accepts_half {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (size : ItemKind.half.Range ε x)
    (b : Fin m) (half : (s.raw.tag b).half = true) :
    s.raw.tag b ≠ .frozen ∧ s.raw.assigned b + x ≤ 18 - 2 * ε := by
  have nonempty : s.raw.tag b ≠ .empty := by intro eq; simp [eq, Tag.half] at half
  have content := core.known b nonempty
  cases tag : s.raw.tag b <;> simp only [tag, Tag.half] at half
  all_goals try contradiction
  all_goals have upper := core.ledger.upper b (by simp [tag])
  all_goals rw [tag] at content
  · obtain ⟨y, halfY, eq⟩ := content
    simp only [eq, List.sum_singleton] at upper
    exact ⟨by simp, by linarith [halfY.2, size.2, hε.2]⟩
  · obtain ⟨y, smalls, halfY, small, perm⟩ := content
    rw [perm.sum_eq] at upper
    simp only [List.sum_cons] at upper
    exact ⟨by simp, by linarith [halfY.2, small.2.2, size.2]⟩
  · obtain ⟨y, q, halfY, quarter, eq | eq⟩ := content
    all_goals simp only [eq, List.sum_cons, List.sum_nil] at upper
    all_goals exact ⟨by simp, by linarith [halfY.2, quarter.2, size.2, hε.2]⟩

theorem Core.lastResort_failure_above_small {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (positive : 0 < m)
    (feasible : ListFeasible m (past ++ [x])) (failed : lastResort ε s.raw x = none) :
    6 - 2 * ε < x := by
  by_contra above
  have small : x ≤ 6 - 2 * ε := by linarith
  have loads := lastResort_failure_load core.ledger.frozen (by linarith [hε.1] : (12 : ℝ) ≤ 14 + 2 * ε)
    (by linarith : 12 + x ≤ 18 - 2 * ε) failed
  have sum : (∑ _b : Fin m, (12 : ℝ)) < ∑ b, s.raw.assigned b := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, positive⟩, Finset.mem_univ _⟩
    · intro b _; exact loads b
  have total := feasible.prefix.volume
  have assigned := core.ledger.assigned_sum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  rw [assigned] at sum
  linarith

theorem Core.lastResort_failure_not_dominant {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε)
    (support : Supported ε past s) (feasible : ListFeasible m (past ++ [x])) (failed : lastResort ε s.raw x = none) :
    x ≤ 9 - ε := by
  classical
  by_contra notSmall
  have dominant : 9 - ε < x := lt_of_not_ge notSmall
  by_cases top : 10 + 6 * ε < x
  · have size := (feasible.item_bounds x (by simp)).2
    have loads := lastResort_failure_load core.ledger.frozen
      (by linarith [hε.1] : 6 - 2 * ε ≤ 14 + 2 * ε) (by linarith : (6 - 2 * ε) + x ≤ 18 - 2 * ε) failed
    have bound := core.top_threat_assigned hε support feasible.prefix
    have future := continuation_le_weightThreat feasible hε (topWeight ε) (Or.inl rfl)
    have weight := (topWeight_four_iff hε).mpr top
    simp [loads] at bound
    simp [weightFourCount, weight] at future
    omega
  · have size : x ≤ 10 + 6 * ε := le_of_not_gt top
    have loads := lastResort_failure_load core.ledger.frozen
      (by linarith [hε.1] : 8 - 8 * ε ≤ 14 + 2 * ε) (by linarith : (8 - 8 * ε) + x ≤ 18 - 2 * ε) failed
    have bound := core.big_threat_assigned hε support feasible.prefix
    have future := continuation_le_weightThreat feasible hε (bigWeight ε) (Or.inr (Or.inl rfl))
    have weight := (bigWeight_four_iff hε).mpr dominant
    simp [loads] at bound
    simp [weightFourCount, weight] at future
    omega

theorem Core.lastResort_failure_middle {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (positive : 0 < m)
    (support : Supported ε past s) (feasible : ListFeasible m (past ++ [x])) (failed : lastResort ε s.raw x = none) :
    ItemKind.half.Range ε x ∨ ItemKind.large.Range ε x := by
  have low := core.lastResort_failure_above_small hε positive feasible failed
  have high := core.lastResort_failure_not_dominant hε support feasible failed
  by_cases half : x ≤ 6 + 2 * ε
  · exact Or.inl ⟨low, half⟩
  · exact Or.inr ⟨lt_of_not_ge half, high⟩


theorem Core.lastResort_failure_classes {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (support : Supported ε past s)
    (feasible : ListFeasible m (past ++ [x])) (failed : lastResort ε s.raw x = none) :
    tagCount s.raw.tag .niceOne = 0 ∧ tagCount s.raw.tag .large = 0 := by
  have size := core.lastResort_failure_not_dominant hε support feasible failed
  have loads := lastResort_failure_load core.ledger.frozen
    (by linarith [hε.1] : 9 - ε ≤ 14 + 2 * ε) (by linarith : (9 - ε) + x ≤ 18 - 2 * ε) failed
  constructor
  · apply (tagCount_zero_iff _ _).mpr
    intro b nice
    have bound := (core.niceOne_assigned b nice).2
    linarith [loads b, hε.1]
  · apply (tagCount_zero_iff _ _).mpr
    intro b large
    exact not_lt_of_ge (core.large_assigned hε b large).2 (loads b)

theorem Core.lastResort_failure_weight_deficit {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (positive : 0 < m)
    (feasible : ListFeasible m (past ++ [x])) (failed : lastResort ε s.raw x = none) :
    (past.map (bigWeight ε)).sum + 2 ≤ 4 * m := by
  have low := core.lastResort_failure_above_small hε positive feasible failed
  have weight := bigWeight_middle hε low
  have upper := feasible.paper_weight_bound hε (bigWeight ε) (Or.inr (Or.inl rfl))
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at upper
  omega

theorem Core.lastResort_failure_half_exists {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (positive : 0 < m) (support : Supported ε past s)
    (feasible : ListFeasible m (past ++ [x])) (failed : lastResort ε s.raw x = none) :
    0 < count s.raw.tag Tag.half := by
  have classes := core.lastResort_failure_classes hε support feasible failed
  have upper := core.lastResort_failure_weight_deficit hε positive feasible failed
  have weights := core.weight_budget hε
  omega

theorem Core.lastResort_failure_large {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (positive : 0 < m) (support : Supported ε past s)
    (feasible : ListFeasible m (past ++ [x])) (failed : lastResort ε s.raw x = none) :
    ItemKind.large.Range ε x := by
  rcases core.lastResort_failure_middle hε positive support feasible failed with half | large
  · have none : count s.raw.tag Tag.half = 0 := by
      apply (count_zero _ _).mpr
      intro b
      apply Bool.eq_false_iff.mpr
      intro halfBin
      have fits := core.half_accepts_half hε half b halfBin
      have rejects := (lastResort_none ε s.raw x).mp failed b fits.1
      linarith [fits.2]
    have someHalf := core.lastResort_failure_half_exists hε positive support feasible failed
    omega
  · exact large

theorem Core.lastResort_failure_no_six {m : ℕ} {ε x : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (positive : 0 < m) (support : Supported ε past s)
    (feasible : ListFeasible m (past ++ [x])) (failed : lastResort ε s.raw x = none) :
    ∀ b, ((s.raw.virtual b).map (bigWeight ε)).sum < 6 := by
  have classes := core.lastResort_failure_classes hε support feasible failed
  have upper := core.lastResort_failure_weight_deficit hε positive feasible failed
  have half := core.middle.1
  intro b
  by_contra small
  have surplus := core.surplus_budget hε b (by omega)
  omega

end BinStretching.Starting.Fallback
