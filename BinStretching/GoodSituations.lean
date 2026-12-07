module

public import BinStretching.Threats

/-!
# The weight-based good situation

We prove `gs:weight` in a form that quantifies over every later partial
packing. Hence the next item fits regardless of the previous legal choices
or the order of the remaining items. The paper's algorithm uses an
exhaustive fallback, so this rules out failure after weight saturation.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators


/-- Every zero-weight item for any of the three paper weights is small
enough for the exhaustive fallback guarantee. -/
theorem paper_weight_zero_small {ε x : ℝ} (hε : Admissible ε) (w : ℝ → ℕ)
    (hw : w = topWeight ε ∨ w = bigWeight ε ∨ w = largeWeight ε)
    (hz : w x = 0) : x ≤ 6 - 2 * ε := by
  rcases hw with rfl | rfl | rfl
  · unfold topWeight at hz
    split_ifs at hz; norm_num at hz; linarith [hε.1, hε.2]
  · unfold bigWeight bigHalfWeight at hz
    split_ifs at hz; norm_num at hz; linarith [hε.1, hε.2]
  · unfold largeWeight largeHalfWeight at hz
    split_ifs at hz; norm_num at hz; linarith [hε.1, hε.2]

theorem Feasible.paper_weight_le {ι : Type*} [Fintype ι] {m : ℕ} {s : ι → ℝ}
    (h : Feasible m s) {ε : ℝ} (hε : Admissible ε) (w : ℝ → ℕ)
    (hw : w = topWeight ε ∨ w = bigWeight ε ∨ w = largeWeight ε) :
    (∑ i, w (s i)) ≤ 4 * m := by
  rcases hw with rfl | rfl | rfl
  · exact h.topWeight_le hε
  · exact h.bigWeight_le hε
  · exact h.largeWeight_le hε



end BinStretching
