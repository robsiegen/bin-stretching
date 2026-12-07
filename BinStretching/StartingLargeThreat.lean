module

public import BinStretching.StartingFeasiblePrefix

/-! # The actual large-item threat is at most m - (c - n)

Every complete bin except a nice triple supplies four units of large
weight. Virtual swaps preserve the global item multiset, so this is a
bound on the arrived input, not an assumption about an abstract counter.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

def Tag.largeWeightBin (tag : Tag) : Bool := tag.completeBin && tag != .niceThree

theorem largeWeightBin_count {m : ℕ} (tags : Partition m) :
    count tags Tag.largeWeightBin + tagCount tags .niceThree = count tags Tag.completeBin := by
  simp only [count, tagCount, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases tags b <;> decide

theorem largeWeightBin_bound {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (contents : ContentsInvariant ε s) (invariant : LargeWeightInvariant ε s) (b : Fin m)
    (member : (s.tag b).largeWeightBin = true) : 4 ≤ ((s.virtual b).map (largeWeight ε)).sum := by
  have content := contents b
  cases tag : s.tag b <;> simp only [tag, Tag.largeWeightBin, Tag.completeBin] at member
  all_goals try contradiction
  all_goals simp only [tag] at content
  · obtain ⟨q, _, five⟩ := content; exact five.large_weight hε
  · obtain ⟨q, r, _, _, five⟩ := content; exact five.large_weight hε
  · exact invariant b (Or.inl tag)
  · exact invariant b (Or.inr tag)

theorem items_weight_sum {m : ℕ} (w : ℝ → ℕ) (bins : Fin m → List ℝ) :
    ((items bins).map w).sum = ∑ b, ((bins b).map w).sum := by
  unfold items
  have flat (order : List (Fin m)) : ((order.flatMap bins).map w).sum =
      (order.map (fun b => ((bins b).map w).sum)).sum := by
    induction order with
    | nil => rfl
    | cons b rest ih => simp [ih]
  rw [flat]
  exact Finset.sum_map_toList _ _

theorem largeWeight_count_bound {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (contents : ContentsInvariant ε s) (invariant : LargeWeightInvariant ε s) :
    4 * count s.tag Tag.largeWeightBin ≤ ∑ b, ((s.virtual b).map (largeWeight ε)).sum := by
  simp only [count, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  by_cases member : (s.tag b).largeWeightBin = true
  · simpa only [member, ite_true, mul_one] using largeWeightBin_bound hε contents invariant b member
  · simp [member]

theorem Result.virtual_weight {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) (w : ℝ → ℕ) :
    (∑ b, ((result.final.virtual b).map w).sum) = (result.consumed.map w).sum := by
  have total := (result.history.state.ready.items.2.map w).sum_eq
  simpa only [items_weight_sum, List.map_reverse, List.sum_reverse] using total

theorem Result.arrived_large_weight {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) (hε : Admissible ε) :
    4 * (count result.final.tag Tag.completeBin - tagCount result.final.tag .niceThree) ≤
      (result.consumed.map (largeWeight ε)).sum := by
  have weight := largeWeight_count_bound hε result.history.state.ready.contents (result.large_weight_invariant hε)
  rw [result.virtual_weight] at weight
  have classes := largeWeightBin_count result.final.tag
  omega

theorem Result.large_threat {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) (feasible : ListFeasible m input) :
    weightThreat m (largeWeight ε) result.consumed ≤
      m - (count result.final.tag Tag.completeBin - tagCount result.final.tag .niceThree) := by
  apply weightThreat_bound (result.consumed_feasible feasible) hε (largeWeight ε) (Or.inr (Or.inr rfl))
  have weight := result.arrived_large_weight hε
  omega


end BinStretching.Starting
