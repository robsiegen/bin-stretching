module

public import BinStretching.Weights

/-!
# Weight bounds for feasible continuations

These theorems quantify over any disjoint set of arrived and future items in
one feasible input. They do not assume that a maximum over continuations has
already been constructed. Consequently they apply to every feasible future,
and supply the universal bound needed for the threats in `def:threats`.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators


theorem topWeight_eq_four {ε x : ℝ} (hε : Admissible ε)
    (hx : 10 + 6 * ε < x) : topWeight ε x = 4 := by
  have h1 : ¬x ≤ 3 - 3 * ε := by linarith [hε.1]
  have h2 : ¬x ≤ 5 + ε := by linarith [hε.1]
  have h3 : ¬x ≤ 9 - ε := by linarith [hε.1]
  simp [topWeight, h1, h2, h3, not_le.mpr hx]

theorem bigWeight_eq_four {ε x : ℝ} (hε : Admissible ε)
    (hx : 9 - ε < x) : bigWeight ε x = 4 := by
  have h1 : ¬x ≤ 5 + ε := by linarith [hε.2]
  simp [bigWeight, bigHalfWeight, h1, not_le.mpr hx]

theorem largeWeight_eq_four {ε x : ℝ} (hε : Admissible ε)
    (hx : 6 + 2 * ε < x) : largeWeight ε x = 4 := by
  have h1 : ¬x ≤ 6 - 2 * ε := by linarith [hε.1]
  simp [largeWeight, largeHalfWeight, h1, not_le.mpr hx]




end BinStretching
