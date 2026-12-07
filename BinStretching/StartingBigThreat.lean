module

public import BinStretching.StartingNiceWeightInvariant

/-! # The starting-phase big threat is bounded by the blocking classes

The two half-weight deficits are covered by a nice companion or a surviving
six-unit bin. If neither exists, large weight supplies the stronger bound.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

theorem weightFourCount_mono (w v : ℝ → ℕ) (xs : List ℝ)
    (included : ∀ x, w x = 4 → v x = 4) : weightFourCount w xs ≤ weightFourCount v xs := by
  induction xs with
  | nil => simp [weightFourCount]
  | cons x xs ih =>
    by_cases first : w x = 4
    · have second := included x first
      simp [weightFourCount, first, second] at *; omega
    · by_cases second : v x = 4 <;> simp [weightFourCount, first, second] at * <;> omega

theorem weightThreat_mono {m : ℕ} {ε : ℝ} {arrived : List ℝ}
    (hε : Admissible ε) (feasible : ListFeasible m arrived) (w v : ℝ → ℕ)
    (valid : v = topWeight ε ∨ v = bigWeight ε ∨ v = largeWeight ε)
    (included : ∀ x, w x = 4 → v x = 4) : weightThreat m w arrived ≤ weightThreat m v arrived := by
  obtain ⟨future, continuation, attained⟩ := weightThreat_attained w arrived feasible
  rw [← attained]
  exact (weightFourCount_mono w v future included).trans (continuation_le_weightThreat continuation hε v valid)

theorem bigThreat_le_largeThreat {m : ℕ} {ε : ℝ} {arrived : List ℝ}
    (hε : Admissible ε) (feasible : ListFeasible m arrived) :
    weightThreat m (bigWeight ε) arrived ≤ weightThreat m (largeWeight ε) arrived := by
  apply weightThreat_mono hε feasible _ _ (Or.inr (Or.inr rfl))
  intro x four
  apply (largeWeight_four_iff hε).mpr
  have size := (bigWeight_four_iff hε).mp four
  linarith [hε.2]

theorem topThreat_le_bigThreat {m : ℕ} {ε : ℝ} {arrived : List ℝ}
    (hε : Admissible ε) (feasible : ListFeasible m arrived) :
    weightThreat m (topWeight ε) arrived ≤ weightThreat m (bigWeight ε) arrived := by
  apply weightThreat_mono hε feasible _ _ (Or.inr (Or.inl rfl))
  intro x four
  apply (bigWeight_four_iff hε).mpr
  have size := (topWeight_four_iff hε).mp four
  linarith [hε.1]

namespace Starting

theorem big_units_surplus {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (contents : ContentsInvariant ε s) (b : Fin m) (surplus : 6 ≤ ((s.virtual b).map (bigWeight ε)).sum)
    (notTriple : s.tag b ≠ .niceThree) :
    (∑ i, (s.tag i).bigUnits) + 2 ≤ ∑ i, ((s.virtual i).map (bigWeight ε)).sum := by
  have small : (s.tag b).bigUnits ≤ 4 := by
    cases tag : s.tag b <;> simp_all [Tag.bigUnits]
  have perBin : ∀ i, (s.tag i).bigUnits + (if i = b then 2 else 0) ≤ ((s.virtual i).map (bigWeight ε)).sum := by
    intro i
    by_cases same : i = b
    · subst i; simp only [ite_true]; omega
    · simpa only [same, ite_false, add_zero] using (contents i).big_units hε
  have summed := Finset.sum_le_sum (s := Finset.univ) (fun i _ => perBin i)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using summed

theorem Result.blocking_weight {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) (hε : Admissible ε) :
    4 * count result.final.tag Tag.topBlockedWithoutPair ≤ (result.consumed.map (bigWeight ε)).sum + 2 ∨
    4 * count result.final.tag Tag.topBlockedWithoutPair ≤ (result.consumed.map (largeWeight ε)).sum + 2 := by
  have big := result.big_class_weight hε
  have large := result.large_class_weight hε
  have bigCount := big_units_count result.final.tag
  have largeCount := large_units_count result.final.tag
  have halfBound := result.history.state.middle.1
  have largeBound := result.history.state.middle.2
  by_cases triples : 0 < tagCount result.final.tag .niceThree
  · left; omega
  have noTriples : tagCount result.final.tag .niceThree = 0 := by omega
  rcases result.nice_weight_support hε with one | ⟨b, surplus⟩ | noPairs
  · left; omega
  · have notTriple : result.final.tag b ≠ .niceThree := by
      intro tag
      have positive := count_positive result.final.tag (· == Tag.niceThree) b (by simp [tag])
      change 0 < tagCount result.final.tag .niceThree at positive
      omega
    have extra := big_units_surplus hε result.history.state.ready.contents b surplus notTriple
    rw [result.virtual_weight] at extra
    left; omega
  · right; omega

theorem Result.big_threat {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) (feasible : ListFeasible m input) :
    weightThreat m (bigWeight ε) result.consumed ≤ m - count result.final.tag Tag.topBlockedWithoutPair := by
  have prefixFeasible := result.consumed_feasible feasible
  rcases result.blocking_weight hε with big | large
  · apply weightThreat_bound prefixFeasible hε (bigWeight ε) (Or.inr (Or.inl rfl))
    omega
  · apply (bigThreat_le_largeThreat hε prefixFeasible).trans
    apply weightThreat_bound prefixFeasible hε (largeWeight ε) (Or.inr (Or.inr rfl))
    omega

theorem Result.top_threat_without_pairs {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) (feasible : ListFeasible m input) :
    weightThreat m (topWeight ε) result.consumed ≤ m - count result.final.tag Tag.topBlockedWithoutPair :=
  (topThreat_le_bigThreat hε (result.consumed_feasible feasible)).trans (result.big_threat hε feasible)


end Starting
end BinStretching
