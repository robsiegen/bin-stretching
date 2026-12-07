module

public import BinStretching.StartingHalfTrace

/-! # The new driver completely packs inputs below both stopping thresholds -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem Result.complete_count_le_consumed {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) : count result.final.tag Tag.completeBin ≤ result.consumed.length := by
  have subset : selected result.final.tag Tag.completeBin ⊆ result.final.order.toFinset := by
    intro b member
    have complete : (result.final.tag b).completeBin = true := by simpa [selected] using member
    apply List.mem_toFinset.mpr
    apply (result.history.used b).mpr
    intro empty
    simp [empty, Tag.completeBin] at complete
  have cards := Finset.card_le_card subset
  rw [selected_card, List.toFinset_card_of_nodup result.history.state.ready.order.1] at cards
  exact cards.trans result.opened_bound

theorem Checkpoint.not_dense_of_short {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input)
    (short : (input.length : ℝ) < (3 + ε) / (4 - 2 * ε) * (m : ℝ) + 4) :
    ¬DenseComplete ε checkpoint.final := by
  have bound := checkpoint.prefixResult.complete_count_le_consumed
  have lengths := congrArg List.length checkpoint.inputSplit
  simp only [List.length_append] at lengths
  have natural : count checkpoint.final.tag Tag.completeBin ≤ input.length := by
    change count checkpoint.final.tag Tag.completeBin ≤ checkpoint.consumed.length at bound
    omega
  have realBound : (count checkpoint.final.tag Tag.completeBin : ℝ) ≤ input.length := by exact_mod_cast natural
  intro dense
  unfold DenseComplete at dense
  linarith

theorem Checkpoint.not_trigger_of_small_volume {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (nonneg : ∀ x ∈ input, 0 ≤ x)
    (below : input.sum < (3 + ε) * (m : ℝ) + 100 * (9 - ε)) : ¬Trigger ε checkpoint.final := by
  have counted := checkpoint.prefixResult.counted_le_input hε checkpoint.prefixResult.consumed_nonneg
  have rest : 0 ≤ checkpoint.remaining.sum := List.sum_nonneg (by
    intro x member; apply nonneg x; rw [checkpoint.inputSplit]; exact List.mem_append_right _ member)
  have total := congrArg List.sum checkpoint.inputSplit
  simp only [List.sum_append] at total
  change (∑ b, countedBin ε checkpoint.final (quarterExceptionsFor checkpoint.final) b) ≤ checkpoint.consumed.sum at counted
  have positive : 0 ≤ 9 - ε := by linarith [hε.2]
  have complete : (0 : ℝ) ≤ count checkpoint.final.tag Tag.completeBin := Nat.cast_nonneg _
  have big : (0 : ℝ) ≤ tagCount checkpoint.final.tag .quarterBig := Nat.cast_nonneg _
  intro trigger
  unfold Trigger at trigger
  nlinarith

theorem Checkpoint.complete_of_short {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε) (feasible : ListFeasible m input) (positive : 0 < m)
    (short : (input.length : ℝ) < (3 + ε) / (4 - 2 * ε) * (m : ℝ) + 4)
    (below : input.sum < (3 + ε) * (m : ℝ) + 100 * (9 - ε)) : CompletePhysicalPacking m ε input := by
  rcases checkpoint.resolve hε feasible positive with complete | trigger | weight
  · exact complete
  · exact False.elim (checkpoint.not_trigger_of_small_volume hε (fun x member => (feasible.item_bounds x member).1) below trigger)
  · exact False.elim (checkpoint.not_dense_of_short short weight.1)

end BinStretching.Starting
