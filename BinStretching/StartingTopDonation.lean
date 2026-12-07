module

public import BinStretching.StartingFrozenWeight

/-! # Quarter donors supply the top-threat bound once swap sources are excluded

All quantities below come from the actual run. The remaining hypothesis is
explicit: no complete bin consists of a big item and zero-top-weight items.
Proving its incompatibility with a surviving quarter pair is separate.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

def Tag.topUnits : Tag → ℕ
  | .quarterOne => 1
  | .quarterTwo | .halfBare | .halfSmall | .halfQuarter | .large | .niceOne => 2
  | .quarterBig | .niceTwo | .complete | .frozen => 4
  | .quarterOneFive | .quarterTwoFive => 5
  | .niceThree => 6
  | _ => 0

theorem topWeight_above_nice {ε x : ℝ} (hε : Admissible ε) (above : 5 + ε < x) :
    2 ≤ topWeight ε x := by
  have low : ¬x ≤ 3 - 3 * ε := by linarith [hε.1]
  simp only [topWeight, low, not_le.mpr above, ite_false]
  split_ifs <;> omega

theorem top_units_bound {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (contents : ContentsInvariant ε s) (frozen : FrozenTopInvariant ε s)
    (noSource : ¬∃ b, Swappable ε s b) (b : Fin m) :
    (s.tag b).topUnits ≤ ((s.virtual b).map (topWeight ε)).sum := by
  have content := contents b
  cases tag : s.tag b <;> simp only [Tag.topUnits]
  all_goals try exact Nat.zero_le _
  all_goals simp only [tag] at content
  · obtain ⟨q, quarter, eq⟩ := content
    simpa [eq] using topWeight_positive quarter.1
  · obtain ⟨q, r, quarter, other, eq⟩ := content
    have := topWeight_positive quarter.1
    have := topWeight_positive other.1
    simp only [eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · obtain ⟨q, big, quarter, dominant, eq⟩ := content
    have := topWeight_positive quarter.1
    have := topWeight_dominant hε dominant.1
    simp only [eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · obtain ⟨q, quarter, five⟩ := content; exact five.top_weight hε quarter
  · obtain ⟨q, r, quarter, other, five⟩ := content; exact five.top_weight hε quarter other
  · obtain ⟨h, half, eq⟩ := content
    simpa [eq] using topWeight_middle hε half.1
  · obtain ⟨h, smalls, half, _, perm⟩ := content
    rw [(perm.map (topWeight ε)).sum_eq]
    exact (topWeight_middle hε half.1).trans (weight_sum_member _ (by simp))
  · obtain ⟨h, q, half, _, eq | eq⟩ := content
    all_goals rw [eq]
    all_goals exact (topWeight_middle hε half.1).trans (weight_sum_member _ (by simp))
  · obtain ⟨x, large, eq⟩ := content
    have bound := topWeight_middle hε (show 6 - 2 * ε < x by linarith [large.1, hε.1])
    simpa [eq] using bound
  · obtain ⟨x, nice, eq⟩ := content
    simpa [eq] using topWeight_above_nice hε nice.1
  · obtain ⟨x, y, niceX, niceY, eq⟩ := content
    have := topWeight_above_nice hε niceX.1
    have := topWeight_above_nice hε niceY.1
    simp only [eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · obtain ⟨x, y, z, extra, niceX, niceY, niceZ, _, eq⟩ := content
    have := topWeight_above_nice hε niceX.1
    have := topWeight_above_nice hε niceY.1
    have := topWeight_above_nice hε niceZ.1
    simp only [eq, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rcases Contents.complete_top_weight_or_swappable hε contents b tag with enough | source
    · exact enough
    · exact False.elim (noSource ⟨b, source⟩)
  · exact frozen b tag

theorem top_units_donor_ledger {m : ℕ} (tags : Partition m) :
    4 * count tags Tag.completeBin + (quarterCounts tags).q1 +
      2 * tagCount tags .quarterTwo + 2 * count tags Tag.exceptional ≤ ∑ b, (tags b).topUnits := by
  simp only [quarterCounts, tagCount, count, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _; cases tags b <;> decide

theorem Result.quarter_donor_count {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (pairs : 0 < tagCount result.final.tag .quarterTwo) :
    2 * tagCount result.final.tag .quarterTwo + 2 * count result.final.tag Tag.exceptional ≤
      (quarterCounts result.final.tag).q1 := by
  have balanced := result.history.state.balanced
  have decomposition := q2_decomposition result.final.tag
  have positive : 0 < (quarterCounts result.final.tag).q2 := by omega
  have lower := balanced.2.2 positive
  have half := balanced.1
  have exceptional := exceptional_bound result.history.state.middle result.history.nice
  omega

theorem Result.top_donation_weight {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) (pairs : 0 < tagCount result.final.tag .quarterTwo)
    (noSource : ¬∃ b, Swappable ε result.final b) :
    4 * (count result.final.tag Tag.completeBin + tagCount result.final.tag .quarterTwo +
      count result.final.tag Tag.exceptional) ≤ (result.consumed.map (topWeight ε)).sum := by
  have weights := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    top_units_bound hε result.history.state.ready.contents (result.frozen_top_weight hε) noSource b)
  rw [result.virtual_weight] at weights
  have ledger := top_units_donor_ledger result.final.tag
  have donors := result.quarter_donor_count pairs
  omega

theorem Result.top_threat_with_pairs_of_no_source {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) (feasible : ListFeasible m input) (pairs : 0 < tagCount result.final.tag .quarterTwo)
    (noSource : ¬∃ b, Swappable ε result.final b) :
    weightThreat m (topWeight ε) result.consumed ≤ m -
      (count result.final.tag Tag.completeBin + tagCount result.final.tag .quarterTwo + count result.final.tag Tag.exceptional) := by
  apply weightThreat_bound (result.consumed_feasible feasible) hε (topWeight ε) (Or.inl rfl)
  have weight := result.top_donation_weight hε pairs noSource
  omega

end BinStretching.Starting
