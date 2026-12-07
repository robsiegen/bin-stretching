module

public import BinStretching.StartingFirstFitExceptions

/-! # The remaining top-threat obligation is precisely pair/source exclusion -/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

open scoped BigOperators

theorem top_blocked_card {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (level : Fin m → ℝ)
    (upper : ∀ b, s.tag b ≠ .frozen → level b ≤ (s.virtual b).sum) :
    (Finset.univ.filter (fun b => 6 - 2 * ε < level b)).card ≤
      count s.tag Tag.topBlockedWithoutPair + tagCount s.tag .quarterTwo := by
  simp only [Finset.card_filter, tagCount, count, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  by_cases blocked : 6 - 2 * ε < level b
  · by_cases included : (s.tag b).topBlockedWithoutPair = true
    · simp [blocked, included]
    · have outside : (s.tag b).topBlockedWithoutPair = false := Bool.eq_false_iff.mpr included
      by_cases pair : s.tag b = .quarterTwo
      · simp [blocked, pair, Tag.topBlockedWithoutPair]
      · have bound := (outside_blocking_classes_upper hε contents level upper b outside).2 pair
        linarith
  · simp [blocked]

theorem blocking_class_decomposition {m : ℕ} (tags : Partition m) :
    count tags Tag.topBlockedWithoutPair + tagCount tags .niceOne =
      count tags Tag.completeBin + count tags Tag.exceptional + tagCount tags .quarterBig := by
  simp only [tagCount, count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _; cases tags b <;> decide

theorem Result.top_threat_levels_of_pair_source_exclusion {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (excluded : 0 < tagCount result.final.tag .quarterTwo → ¬∃ b, Swappable ε result.final b)
    (level : Fin m → ℝ)
    (upper : ∀ b, result.final.tag b ≠ .frozen → level b ≤ (result.final.virtual b).sum) :
    weightThreat m (topWeight ε) result.consumed ≤
      m - (Finset.univ.filter (fun b => 6 - 2 * ε < level b)).card := by
  by_cases pairs : 0 < tagCount result.final.tag .quarterTwo
  · have noBig : tagCount result.final.tag .quarterBig = 0 := by
      rcases result.history.priority with none | none
      · omega
      · exact none
    have classes := blocking_class_decomposition result.final.tag
    have counted := top_blocked_card hε result.history.state.ready.contents level upper
    have budget := result.top_threat_with_pairs_of_no_source hε feasible pairs (excluded pairs)
    omega
  · have noPairs : tagCount result.final.tag .quarterTwo = 0 := by omega
    have counted := top_blocked_card_no_pairs hε result.history.state.ready.contents level upper noPairs
    exact (result.top_threat_without_pairs hε feasible).trans (Nat.sub_le_sub_left counted m)



end BinStretching.Starting
