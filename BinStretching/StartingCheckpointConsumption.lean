module

public import BinStretching.StartingDenseWeight

/-! # Short inputs are consumed completely by the checkpoint driver itself -/

@[expose] public section

namespace BinStretching.Starting

theorem topWeight_length_bound (ε : ℝ) (input : List ℝ) :
    (input.map (topWeight ε)).sum ≤ 4 * input.length := by
  induction input with
  | nil => simp
  | cons x rest ih =>
    have bound : topWeight ε x ≤ 4 := by unfold topWeight; split_ifs <;> decide
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem Checkpoint.not_saturated_of_short {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (short : input.length < m) : ¬TopSaturated ε checkpoint.final := by
  have length := congrArg List.length checkpoint.inputSplit
  simp only [List.length_append] at length
  have weight := topWeight_length_bound ε checkpoint.consumed
  intro saturated
  unfold TopSaturated at saturated
  have equality := checkpoint.prefixResult.virtual_weight (topWeight ε)
  simp only [Checkpoint.prefixResult] at equality
  rw [equality] at saturated
  omega

theorem Checkpoint.consumes_short {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (nonneg : ∀ x ∈ input, 0 ≤ x)
    (few : input.length < m)
    (short : (input.length : ℝ) < (3 + ε) / (4 - 2 * ε) * (m : ℝ) + 4)
    (below : input.sum < (3 + ε) * (m : ℝ) + 100 * (9 - ε)) :
    checkpoint.remaining = [] ∧ checkpoint.consumed = input := by
  have done : checkpoint.remaining = [] := by
    rcases checkpoint.terminal with done | trigger | simple | weight | saturated
    · exact done
    · exact False.elim (checkpoint.not_trigger_of_small_volume hε nonneg below trigger)
    · exact False.elim (checkpoint.not_dense_of_short short simple.1)
    · exact False.elim (checkpoint.not_dense_of_short short weight.1)
    · exact False.elim (checkpoint.not_saturated_of_short few saturated)
  exact ⟨done, by simpa only [done, List.append_nil] using checkpoint.inputSplit.symm⟩

end BinStretching.Starting
