module

public import BinStretching.StartingLargeThreat

/-! # Weight supplied by each actual starting-phase bin class -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

def Tag.bigUnits : Tag → ℕ
  | .quarterBig | .quarterOneFive | .quarterTwoFive | .niceTwo | .complete | .frozen => 4
  | .halfBare | .halfSmall | .halfQuarter | .large | .niceOne => 2
  | .niceThree => 6
  | _ => 0

def Tag.largeUnits : Tag → ℕ
  | .quarterBig | .quarterOneFive | .quarterTwoFive | .large | .complete | .frozen => 4
  | .halfBare | .halfSmall | .halfQuarter => 2
  | _ => 0

def Tag.topBlockedWithoutPair : Tag → Bool
  | .quarterBig | .quarterOneFive | .quarterTwoFive | .halfBare | .halfSmall | .halfQuarter
  | .large | .niceTwo | .niceThree | .complete | .frozen => true
  | _ => false

theorem bigWeight_above_nice {ε x : ℝ} (above : 5 + ε < x) : 2 ≤ bigWeight ε x := by
  simp only [bigWeight, bigHalfWeight, not_le.mpr above, ite_false]
  split_ifs <;> norm_num

theorem Contents.big_units {ε : ℝ} {tag : Tag} {xs : List ℝ}
    (hε : Admissible ε) (contents : Contents ε tag xs) : tag.bigUnits ≤ (xs.map (bigWeight ε)).sum := by
  cases tag
  all_goals try exact Nat.zero_le _
  · exact (contents.quarterBig_complete hε).1
  · obtain ⟨q, _, five⟩ := contents; exact (five.complete hε).1
  · obtain ⟨q, r, _, _, five⟩ := contents; exact (five.complete hε).1
  · obtain ⟨h, half, rfl⟩ := contents
    simpa [Tag.bigUnits] using bigWeight_middle hε half.1
  · obtain ⟨h, smalls, half, _, perm⟩ := contents
    rw [(perm.map (bigWeight ε)).sum_eq]
    exact (bigWeight_middle hε half.1).trans (weight_sum_member _ (by simp))
  · obtain ⟨h, q, half, _, eq | eq⟩ := contents
    all_goals rw [eq]
    all_goals exact (bigWeight_middle hε half.1).trans (weight_sum_member _ (by simp))
  · obtain ⟨x, large, rfl⟩ := contents
    have bound := bigWeight_middle hε (show 6 - 2 * ε < x by linarith [large.1, hε.1])
    simpa [Tag.bigUnits] using bound
  · obtain ⟨x, nice, rfl⟩ := contents
    simpa [Tag.bigUnits] using bigWeight_above_nice nice.1
  · obtain ⟨x, y, niceX, niceY, rfl⟩ := contents
    have := bigWeight_above_nice niceX.1
    have := bigWeight_above_nice niceY.1
    simp only [Tag.bigUnits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · obtain ⟨x, y, z, extra, niceX, niceY, niceZ, _, rfl⟩ := contents
    have := bigWeight_above_nice niceX.1
    have := bigWeight_above_nice niceY.1
    have := bigWeight_above_nice niceZ.1
    simp only [Tag.bigUnits, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · exact contents.1
  · exact contents.1

theorem Contents.large_units {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (contents : ContentsInvariant ε s) (invariant : LargeWeightInvariant ε s) (b : Fin m) :
    (s.tag b).largeUnits ≤ ((s.virtual b).map (largeWeight ε)).sum := by
  have content := contents b
  cases tag : s.tag b <;> simp only [Tag.largeUnits]
  all_goals try exact Nat.zero_le _
  all_goals simp only [tag] at content
  · exact content.quarterBig_large_weight hε
  · obtain ⟨q, _, five⟩ := content; exact five.large_weight hε
  · obtain ⟨q, r, _, _, five⟩ := content; exact five.large_weight hε
  · obtain ⟨h, half, eq⟩ := content
    rw [eq]; simpa using largeWeight_middle half.1
  · obtain ⟨h, smalls, half, _, perm⟩ := content
    rw [(perm.map (largeWeight ε)).sum_eq]
    exact (largeWeight_middle half.1).trans (weight_sum_member _ (by simp))
  · obtain ⟨h, q, half, _, eq | eq⟩ := content
    all_goals rw [eq]
    all_goals exact (largeWeight_middle half.1).trans (weight_sum_member _ (by simp))
  · obtain ⟨x, large, eq⟩ := content
    simp [eq, largeWeight_large hε large.1]
  · exact invariant b (Or.inl tag)
  · exact invariant b (Or.inr tag)

theorem big_units_count {m : ℕ} (tags : Partition m) :
    (∑ b, (tags b).bigUnits) + 2 * (count tags Tag.half + tagCount tags .large) =
      4 * count tags Tag.topBlockedWithoutPair + 2 * (tagCount tags .niceOne + tagCount tags .niceThree) := by
  simp only [tagCount, count, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.mul_add]
  apply Finset.sum_congr rfl
  intro b _; cases tags b <;> decide

theorem large_units_count {m : ℕ} (tags : Partition m) :
    (∑ b, (tags b).largeUnits) + 4 * (tagCount tags .niceTwo + tagCount tags .niceThree) +
      2 * count tags Tag.half = 4 * count tags Tag.topBlockedWithoutPair := by
  simp only [tagCount, count, Nat.mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _; cases tags b <;> decide

theorem Result.big_class_weight {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) (hε : Admissible ε) :
    (∑ b, (result.final.tag b).bigUnits) ≤ (result.consumed.map (bigWeight ε)).sum := by
  rw [← result.virtual_weight]
  exact Finset.sum_le_sum (fun b _ => (result.history.state.ready.contents b).big_units hε)

theorem Result.large_class_weight {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) (hε : Admissible ε) :
    (∑ b, (result.final.tag b).largeUnits) ≤ (result.consumed.map (largeWeight ε)).sum := by
  rw [← result.virtual_weight]
  exact Finset.sum_le_sum (fun b _ => Contents.large_units hε result.history.state.ready.contents (result.large_weight_invariant hε) b)

end BinStretching.Starting
