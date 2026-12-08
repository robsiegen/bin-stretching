module

public import BinStretching.ListInput
public import BinStretching.GoodSituations
public import Mathlib.Data.Nat.Find

/-!
# Attained maximum threats over feasible finite continuations

Continuations may contain arbitrary strictly positive real sizes, with repeated
sizes kept as distinct list positions. We maximize the number of items
with weight four, allowing other items in the same continuation. For each
paper weight the proved `4m` bound justifies searching only counts `0..m`.
The definition is mathematical and noncomputable; it is not an efficient
procedure for evaluating threats during an implementation.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators
noncomputable section

def weightFourCount (w : ℝ → ℕ) (xs : List ℝ) : ℕ :=
  xs.countP (fun x => decide (w x = 4))

def weightThreat (m : ℕ) (w : ℝ → ℕ) (arrived : List ℝ) : ℕ := by
  classical
  exact Nat.findGreatest
    (fun n => ∃ future : List ℝ,
      ListFeasible m (arrived ++ future) ∧ weightFourCount w future = n) m

theorem list_weight_sum (w : ℝ → ℕ) (xs : List ℝ) :
    (xs.map w).sum = ∑ i : Fin xs.length, w (xs.get i) := by
  have he : List.ofFn (fun i : Fin xs.length => w (xs.get i)) = xs.map w := by
    change List.ofFn (w ∘ (fun i : Fin xs.length => xs.get i)) = xs.map w
    rw [← List.map_ofFn, List.ofFn_get]
  rw [← he, List.sum_ofFn]

theorem ListFeasible.paper_weight_bound {m : ℕ} {xs : List ℝ}
    (h : ListFeasible m xs) {ε : ℝ} (hε : Admissible ε) (w : ℝ → ℕ)
    (hw : w = topWeight ε ∨ w = bigWeight ε ∨ w = largeWeight ε) :
    (xs.map w).sum ≤ 4 * m := by
  rw [list_weight_sum]
  exact h.paper_weight_le hε w hw

theorem weightFourCount_bound (w : ℝ → ℕ) (xs : List ℝ) :
    4 * weightFourCount w xs ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp [weightFourCount]
  | cons x xs ih =>
    by_cases hx : w x = 4
    · simp [weightFourCount, hx] at *
      omega
    · simp [weightFourCount, hx] at *
      omega

theorem continuation_weightFourCount_le {m : ℕ} {arrived future : List ℝ}
    (h : ListFeasible m (arrived ++ future)) {ε : ℝ} (hε : Admissible ε)
    (w : ℝ → ℕ) (hw : w = topWeight ε ∨ w = bigWeight ε ∨ w = largeWeight ε) :
    weightFourCount w future ≤ m := by
  have hb := h.paper_weight_bound hε w hw
  simp only [List.map_append, List.sum_append] at hb
  have hc := weightFourCount_bound w future
  omega


/-- A feasible prefix has a continuation attaining the maximum, since
the empty continuation witnesses a nonempty set of admissible counts. -/
theorem weightThreat_attained {m : ℕ} (w : ℝ → ℕ) (arrived : List ℝ)
    (h : ListFeasible m arrived) :
    ∃ future : List ℝ, ListFeasible m (arrived ++ future) ∧
      weightFourCount w future = weightThreat m w arrived := by
  classical
  unfold weightThreat
  apply Nat.findGreatest_spec
    (P := fun n => ∃ future : List ℝ,
      ListFeasible m (arrived ++ future) ∧ weightFourCount w future = n) (Nat.zero_le m)
  exact ⟨[], by simpa using h, by simp [weightFourCount]⟩

/-- Every feasible continuation is bounded by the maximum threat. -/
theorem continuation_le_weightThreat {m : ℕ} {arrived future : List ℝ}
    (h : ListFeasible m (arrived ++ future)) {ε : ℝ} (hε : Admissible ε)
    (w : ℝ → ℕ) (hw : w = topWeight ε ∨ w = bigWeight ε ∨ w = largeWeight ε) :
    weightFourCount w future ≤ weightThreat m w arrived := by
  classical
  apply Nat.le_findGreatest (continuation_weightFourCount_le h hε w hw)
  exact ⟨future, h, rfl⟩

/-- `cor:threats` for the actual maximum, including its rounding slack
of three units of weight. -/
theorem weightThreat_bound {m : ℕ} {arrived : List ℝ} (h : ListFeasible m arrived)
    {ε : ℝ} (hε : Admissible ε) (w : ℝ → ℕ)
    (hw : w = topWeight ε ∨ w = bigWeight ε ∨ w = largeWeight ε)
    (k : ℕ) (hweight : 4 * k ≤ (arrived.map w).sum + 3) :
    weightThreat m w arrived ≤ m - k := by
  obtain ⟨future, hfeas, hcount⟩ := weightThreat_attained w arrived h
  have hb := hfeas.paper_weight_bound hε w hw
  simp only [List.map_append, List.sum_append] at hb
  have hc := weightFourCount_bound w future
  omega

theorem topWeight_four_iff {ε x : ℝ} (hε : Admissible ε) :
    topWeight ε x = 4 ↔ 10 + 6 * ε < x := by
  constructor
  · intro h
    unfold topWeight at h
    split_ifs at h <;> norm_num at h; linarith
  · exact topWeight_eq_four hε

theorem bigWeight_four_iff {ε x : ℝ} (hε : Admissible ε) :
    bigWeight ε x = 4 ↔ 9 - ε < x := by
  constructor
  · intro h
    unfold bigWeight bigHalfWeight at h
    split_ifs at h <;> norm_num at h; linarith
  · exact bigWeight_eq_four hε

theorem largeWeight_four_iff {ε x : ℝ} (hε : Admissible ε) :
    largeWeight ε x = 4 ↔ 6 + 2 * ε < x := by
  constructor
  · intro h
    unfold largeWeight largeHalfWeight at h
    split_ifs at h <;> norm_num at h; linarith
  · exact largeWeight_eq_four hε

theorem topCount_eq_weightFourCount {ε : ℝ} (hε : Admissible ε) (xs : List ℝ) :
    topCount ε xs = weightFourCount (topWeight ε) xs := by
  classical
  unfold topCount weightFourCount
  simp only [topWeight_four_iff hε]

/-- The First Fit good situation with the actual maximum top threat as
its hypothesis. This closes the threat-budget connection for the
partitioned finite-input formulation of `thm:ffcase`. -/
theorem firstFit_case {v r : ℕ} {ε : ℝ} (hε : Admissible ε)
    (α : ℝ) (hα : 0 < α) (m f : ℕ) (hcount : m = f + r + v)
    (heavy : ℝ) (hheavy : (12 + α) * (f : ℝ) ≤ heavy)
    (other : Fin r → ℝ) (hother : ∀ i, 8 - 8 * ε < other i)
    (hexceptions : (Finset.univ.filter (fun i => other i ≤ 9 - ε)).card ≤ 2)
    (hthreshold : (3 + ε) / (3 + ε + α) * (m : ℝ) + 4 ≤ (f : ℝ))
    (initial : Fin v → ℝ) (hinitial : ∀ i, 0 ≤ initial i)
    (hmax : ∀ i, initial i ≤ 8 - 8 * ε) (horder : Antitone initial)
    (arrivedItems xs : List ℝ) (hfeas : ListFeasible m (arrivedItems ++ xs))
    (hprefix : arrivedItems.sum = heavy + (∑ i, other i) + ∑ i, initial i)
    (htop : weightThreat m (topWeight ε) arrivedItems ≤ (lowBins ε initial).card) :
    ∃ final,
      FirstFitRun (fun i => 18 - 2 * ε - initial i) (fun _ => []) xs final ∧
      (∀ i, initial i + (final i).sum ≤ 18 - 2 * ε) ∧
      heavy + (∑ i, other i) + (∑ i, (initial i + (final i).sum)) = (arrivedItems ++ xs).sum := by
  apply firstFit_case_from_feasible hε α hα m f hcount heavy hheavy other hother
    hexceptions hthreshold initial hinitial hmax horder arrivedItems xs hfeas hprefix
  rw [topCount_eq_weightFourCount hε]
  exact (continuation_le_weightThreat hfeas hε (topWeight ε) (Or.inl rfl)).trans htop

end
end BinStretching
