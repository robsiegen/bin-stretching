module

public import BinStretching.StartingCompleteJump

/-! # Explicit alternatives when the complete-bin threshold is first reached -/

@[expose] public section

namespace BinStretching.Starting

theorem HistoryInvariant.quarterBig_card_bound {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (history : HistoryInvariant ε xs s) : tagCount s.tag .quarterBig ≤ 15 := by
  apply normalized_big_bound _ history.state.balanced history.state.normalized
  intro pairs
  rcases history.priority with zero | zero
  · omega
  · exact zero

theorem lowStart_zero_single {m : ℕ} {s : Partition m} (low : count s Tag.lowStart = 0) :
    tagCount s .quarterOne = 0 := by
  apply (tagCount_zero_iff s _).mpr
  intro b single
  have none := (count_zero s Tag.lowStart).mp low b
  simp [single, Tag.lowStart] at none

theorem HistoryInvariant.quarterFive_from_pairs {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (history : HistoryInvariant ε xs s) (low : count s.tag Tag.lowStart = 0)
    (pairs : 0 < tagCount s.tag .quarterTwo) :
    2 * tagCount s.tag .quarterTwo + 11 ≤ tagCount s.tag .quarterOneFive := by
  have noBig : tagCount s.tag .quarterBig = 0 := by
    rcases history.priority with zero | zero
    · omega
    · exact zero
  have singles := lowStart_zero_single low
  have q1 := q1_decomposition s.tag
  have q2 := q2_decomposition s.tag
  have lower := history.state.balanced.2.2 (show 0 < (quarterCounts s.tag).q2 by omega)
  have half := history.state.balanced.1
  omega

theorem advance_first_dense_pairs_lower {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s t : State m}
    (history : HistoryInvariant ε xs s) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (notDense : ¬DenseComplete ε s) (step : advance ε s x = some t)
    (low : count t.tag Tag.lowStart = 0) (fewEmpty : tagCount t.tag .empty < 8) :
    (m : ℝ) / 5 - 33 < tagCount t.tag .quarterTwo := by
  have after := history.advance hε nonneg step
  have growth : (count t.tag Tag.completeBin : ℝ) ≤ count s.tag Tag.completeBin + 3 := by
    exact_mod_cast advance_complete_count_upper history.state.normalized step
  have before : (count s.tag Tag.completeBin : ℝ) < (3 + ε) / (4 - 2 * ε) * m + 4 := lt_of_not_ge notDense
  have upper := firstFit_threshold_upper hε m
  have countUpper : (count t.tag Tag.completeBin : ℝ) < (4 : ℝ) / 5 * m + 7 := by linarith
  have counts := starting_class_partition t.tag
  rw [low, Nat.add_zero] at counts
  have partition : (count t.tag Tag.completeBin : ℝ) + tagCount t.tag .quarterTwo +
      count t.tag Tag.exceptional + tagCount t.tag .empty + tagCount t.tag .quarterBig = m := by
    exact_mod_cast counts
  have big : (tagCount t.tag .quarterBig : ℝ) ≤ 15 := by exact_mod_cast after.quarterBig_card_bound
  have exceptional : (count t.tag Tag.exceptional : ℝ) ≤ 4 := by
    exact_mod_cast exceptional_bound after.state.middle after.nice
  have empty : (tagCount t.tag .empty : ℝ) ≤ 7 := by exact_mod_cast (show tagCount t.tag .empty ≤ 7 by omega)
  linarith

theorem advance_first_dense_many_quarters {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s t : State m}
    (history : HistoryInvariant ε xs s) (hε : Admissible ε) (nonneg : 0 ≤ x) (large : 16000 ≤ m)
    (notDense : ¬DenseComplete ε s) (step : advance ε s x = some t)
    (low : count t.tag Tag.lowStart = 0) (fewEmpty : tagCount t.tag .empty < 8) :
    100 ≤ tagCount t.tag .quarterTwo ∧ 200 ≤ tagCount t.tag .quarterOneFive := by
  have bound := advance_first_dense_pairs_lower history hε nonneg notDense step low fewEmpty
  have bins : (16000 : ℝ) ≤ m := by exact_mod_cast large
  have pairs : 100 ≤ tagCount t.tag .quarterTwo := by
    have realPairs : (100 : ℝ) ≤ tagCount t.tag .quarterTwo := by linarith
    exact_mod_cast realPairs
  have fives := (history.advance hε nonneg step).quarterFive_from_pairs low (by omega)
  exact ⟨pairs, by omega⟩

theorem Result.dense_entry_alternative {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (nonneg : 0 ≤ x) (large : 16000 ≤ m)
    (beforeTrigger : ¬Trigger ε result.final)
    (firstEntry : 0 < count result.final.tag Tag.lowStart ∨ ¬DenseComplete ε result.final)
    (t : State m) (step : advance ε result.final x = some t) (low : count t.tag Tag.lowStart = 0) :
    8 ≤ tagCount t.tag .empty ∨ (100 ≤ tagCount t.tag .quarterTwo ∧ 200 ≤ tagCount t.tag .quarterOneFive) := by
  rcases firstEntry with oldLow | notDense
  · exact Or.inl (result.eight_empty_after_one hε large oldLow beforeTrigger t step)
  · by_cases enough : 8 ≤ tagCount t.tag .empty
    · exact Or.inl enough
    · exact Or.inr (advance_first_dense_many_quarters result.history hε nonneg large notDense step low (by omega))

end BinStretching.Starting
