module

public import BinStretching.StartingInterveningItems

/-! # Large weight after the eight-bin reserve has been exhausted -/

@[expose] public section

namespace BinStretching.Starting

theorem Result.eight_empty_large_weight {m : ℕ} {ε : ℝ} {past input arrivals : List ℝ}
    (before : Result m ε past) (after : Result m ε input) (hε : Admissible ε)
    (good : WeightBased ε before.final) (execution : FirstFitAvoidingTrace ε before.final arrivals after.final)
    (feasible : ListFeasible m input)
    (empty : ¬∃ b, after.final.tag b = .empty) (notSaturated : ¬TopSaturated ε after.final)
    (noSix : ∀ b, ((after.final.virtual b).map (bigWeight ε)).sum < 6)
    (b : Fin m) (loaded : after.final.tag b = .halfSmall ∨ after.final.tag b = .halfQuarter) :
    4 * m ≤ (after.consumed.map (largeWeight ε)).sum + 2 := by
  have sizes := after.intervening_sizes before.final execution.trace.run feasible
  have nonneg : ∀ x ∈ arrivals, 0 ≤ x := fun x member => (sizes x member).1
  have bounded : ∀ x ∈ arrivals, x ≤ 12 := fun x member => (sizes x member).2
  obtain ⟨i, new, opening⟩ := before.eight_empty_force_new_dominant after hε good execution nonneg feasible empty notSaturated noSix b loaded
  have noOne := before.dominant_no_niceOne_final hε good.1 execution nonneg bounded noSix i new opening
  have nice := after.no_nice_of_noOne_noSix hε noOne noSix
  have low := execution.no_low hε good.1 before.frozen_volume good.2.1
  have noPairs : tagCount after.final.tag .quarterTwo = 0 := by
    by_contra positive
    have weight := after.top_saturated_of_pairs_no_low_empty hε feasible low empty (Nat.pos_of_ne_zero positive)
    apply notSaturated
    unfold TopSaturated
    rw [after.virtual_weight]
    exact weight
  have partition := blocking_class_partition after.final.tag
  have noEmpty := no_empty_count empty
  have ledger := large_units_count after.final.tag
  have weights := after.large_class_weight hε
  have half := after.history.state.middle.1
  omega




end BinStretching.Starting
