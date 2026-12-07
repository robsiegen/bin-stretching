module

public import BinStretching.StartingPrefix

/-! # The retained quarter-five surplus prevents quarter pairs from disappearing -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem top_units_surplus_ledger {m : ℕ} (tags : Partition m) :
    4 * count tags Tag.completeBin + 4 * tagCount tags .quarterBig +
      2 * tagCount tags .quarterTwo + 2 * count tags Tag.exceptional +
      tagCount tags .quarterOneFive ≤ ∑ b, (tags b).topUnits := by
  simp only [tagCount, count, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _; cases tags b <;> decide

theorem no_pairs_surplus_contradiction {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (frozen : FrozenTopInvariant ε s)
    (noSource : ¬∃ b, Swappable ε s b) (low : count s.tag Tag.lowStart = 0)
    (pairs : tagCount s.tag .quarterTwo = 0) (exceptions : count s.tag Tag.exceptional ≤ 4)
    (fewEmpty : tagCount s.tag .empty < 8) (surplus : 37 ≤ tagCount s.tag .quarterOneFive)
    (upper : (∑ b, ((s.virtual b).map (topWeight ε)).sum) ≤ 4 * m) : False := by
  have weights := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    top_units_bound hε contents frozen noSource b)
  have ledger := top_units_surplus_ledger s.tag
  have partition := starting_class_partition s.tag
  omega

theorem advance_no_source_from_pairs {m : ℕ} {ε x : ℝ} {past : List ℝ} {s t : State m}
    (ready : Ready ε past s) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (noSource : ¬∃ b, Swappable ε s b) (pairs : 0 < tagCount s.tag .quarterTwo)
    (step : advance ε s x = some t) : ¬∃ b, Swappable ε t b := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    rintro ⟨b, source⟩
    have placed := postprocess_swappable_origin (ready.dispatched hε nonneg choice found) hε choice b source
    rcases dispatch_swappable_origin ready hε choice found b placed with old | ⟨_, _, zero⟩
    · exact noSource ⟨b, old⟩
    · omega

theorem advance_empty_count_mono {m : ℕ} {ε x : ℝ} {past : List ℝ} {s t : State m}
    (ready : Ready ε past s) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (step : advance ε s x = some t) : tagCount t.tag .empty ≤ tagCount s.tag .empty := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    rw [postprocess_empty_count]
    have content := dispatch_contents hε nonneg ready.contents choice found
    have target : choice.target ≠ .empty := by
      intro empty
      rw [empty] at content
      simp [Contents] at content
    have update := count_update s.tag (· == Tag.empty) choice.bin choice.target
    simp [target] at update
    change count (Function.update s.tag choice.bin choice.target) (· == Tag.empty) ≤ count s.tag (· == Tag.empty)
    omega

theorem Result.quarter_pairs_survive {m : ℕ} {ε x : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (beforeTrigger : ¬Trigger ε result.final) (empty : ∃ b, result.final.tag b = .empty)
    (dense : DenseComplete ε result.final) (low : count result.final.tag Tag.lowStart = 0)
    (pairs : 0 < tagCount result.final.tag .quarterTwo)
    (surplus : 37 ≤ tagCount result.final.tag .quarterOneFive)
    (fewEmpty : tagCount result.final.tag .empty < 8) (notGood : ¬SimpleFillUp ε result.final)
    (t : State m) (step : advance ε result.final x = some t)
    (feasible : ListFeasible m (result.consumed ++ [x])) : 0 < tagCount t.tag .quarterTwo := by
  let after := result.afterOne hε nonneg beforeTrigger empty t step
  have noBig : tagCount result.final.tag .quarterBig = 0 := by
    rcases result.history.priority with zero | zero
    · omega
    · exact zero
  have fives := advance_quarterFive_count_mono result.history.state.normalized noBig low step
  have empties := advance_empty_count_mono result.history.state.ready hε nonneg step
  have noSource := advance_no_source_from_pairs result.history.state.ready hε nonneg
    (result.no_source_with_quarters hε (Or.inr pairs)) pairs step
  have newLow := advance_no_low_before_simpleFillUp hε result.frozen_volume dense low notGood step
  have upper := feasible.paper_weight_bound hε (topWeight ε) (Or.inl rfl)
  have weights := after.virtual_weight (topWeight ε)
  have zeroImpossible : tagCount t.tag .quarterTwo ≠ 0 := by
    intro zero
    apply no_pairs_surplus_contradiction hε after.history.state.ready.contents
      (after.frozen_top_weight hε) noSource newLow zero after.middle_exceptions
      (by change tagCount t.tag .empty < 8; omega)
      (by change 37 ≤ tagCount t.tag .quarterOneFive; omega)
    rw [weights]
    exact upper
  exact Nat.pos_of_ne_zero zeroImpossible

end BinStretching.Starting
