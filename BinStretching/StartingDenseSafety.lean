module

public import BinStretching.StartingQuarterSurplus

/-! # A historical invariant excludes exhaustion before a good situation -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

noncomputable def WeightBased {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  DenseComplete ε s ∧ count s.tag Tag.lowStart = 0 ∧ 8 ≤ tagCount s.tag .empty

noncomputable def TopSaturated {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  (∑ b, ((s.virtual b).map (topWeight ε)).sum) = 4 * m

noncomputable def GoodState {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  SimpleFillUp ε s ∨ WeightBased ε s ∨ TopSaturated ε s

noncomputable def DenseQuarterInvariant {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  DenseComplete ε s → count s.tag Tag.lowStart = 0 →
    0 < tagCount s.tag .quarterTwo ∧ 37 ≤ tagCount s.tag .quarterOneFive ∧ tagCount s.tag .empty < 8

theorem initial_denseQuarter {m : ℕ} {ε : ℝ} (hε : Admissible ε) :
    DenseQuarterInvariant ε (initial m) := by
  intro dense
  have fraction : 0 ≤ (3 + ε) / (4 - 2 * ε) := div_nonneg (by linarith [hε.1]) (by linarith [hε.2])
  have product := mul_nonneg fraction (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  simp [DenseComplete, initial, count, Tag.completeBin] at dense
  linarith

theorem Result.denseQuarter_advance {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (nonneg : 0 ≤ x) (large : 16000 ≤ m)
    (invariant : DenseQuarterInvariant ε result.final)
    (beforeTrigger : ¬Trigger ε result.final) (empty : ∃ b, result.final.tag b = .empty)
    (notSimple : ¬SimpleFillUp ε result.final)
    (t : State m) (step : advance ε result.final x = some t)
    (feasible : ListFeasible m (result.consumed ++ [x])) (notWeightBased : ¬WeightBased ε t) :
    DenseQuarterInvariant ε t := by
  intro dense low
  by_cases old : DenseComplete ε result.final ∧ count result.final.tag Tag.lowStart = 0
  · obtain ⟨pairs, surplus, fewEmpty⟩ := invariant old.1 old.2
    have noBig : tagCount result.final.tag .quarterBig = 0 := by
      rcases result.history.priority with zero | zero
      · omega
      · exact zero
    have fives := advance_quarterFive_count_mono result.history.state.normalized noBig old.2 step
    have empties := advance_empty_count_mono result.history.state.ready hε nonneg step
    exact ⟨result.quarter_pairs_survive hε nonneg beforeTrigger empty old.1 old.2 pairs surplus
      fewEmpty notSimple t step feasible, by omega, by omega⟩
  · have first : 0 < count result.final.tag Tag.lowStart ∨ ¬DenseComplete ε result.final := by
      by_cases wasDense : DenseComplete ε result.final
      · left; by_contra zero; exact old ⟨wasDense, by omega⟩
      · exact Or.inr wasDense
    rcases result.dense_entry_alternative hε nonneg large beforeTrigger first t step low with enough | ⟨pairs, fives⟩
    · exact False.elim (notWeightBased ⟨dense, low, enough⟩)
    · refine ⟨by omega, by omega, ?_⟩
      by_contra enough
      exact notWeightBased ⟨dense, low, by omega⟩

theorem Result.empty_before_good {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input) (large : 16000 ≤ m)
    (invariant : DenseQuarterInvariant ε result.final) (beforeTrigger : ¬Trigger ε result.final)
    (notGood : ¬GoodState ε result.final) : ∃ b, result.final.tag b = .empty := by
  by_contra none
  rcases result.no_empty_terminal_cases hε feasible large beforeTrigger none with saturated | ⟨low, noPairs, dense⟩
  · apply notGood
    right; right
    unfold TopSaturated
    rw [result.virtual_weight]
    exact saturated
  · have pairs := (invariant dense low).1
    omega

end BinStretching.Starting
