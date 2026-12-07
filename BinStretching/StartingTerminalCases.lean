module

public import BinStretching.StartingWeightContinuation

/-! # The remaining terminal cases of the concrete starting-phase driver -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem starting_class_partition {m : ℕ} (tags : Partition m) :
    count tags Tag.completeBin + tagCount tags .quarterTwo + count tags Tag.exceptional +
      tagCount tags .empty + count tags Tag.lowStart + tagCount tags .quarterBig = m := by
  simp only [count, tagCount, ← Finset.sum_add_distrib]
  have point : ∀ b : Fin m,
      (if (tags b).completeBin then 1 else 0) + (if tags b == .quarterTwo then 1 else 0) +
      (if (tags b).exceptional then 1 else 0) + (if tags b == .empty then 1 else 0) +
      (if (tags b).lowStart then 1 else 0) + (if tags b == .quarterBig then 1 else 0) = (1 : ℕ) := by
    intro b; cases tags b <;> decide
  simp only [point, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem no_empty_count {m : ℕ} {s : State m} (none : ¬∃ b, s.tag b = .empty) : tagCount s.tag .empty = 0 :=
  (tagCount_zero_iff s.tag _).mpr (fun b tag => none ⟨b, tag⟩)

theorem Result.top_saturated_of_pairs_no_low_empty {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (low : count result.final.tag Tag.lowStart = 0) (none : ¬∃ b, result.final.tag b = .empty)
    (pairs : 0 < tagCount result.final.tag .quarterTwo) :
    (result.consumed.map (topWeight ε)).sum = 4 * m := by
  have noSource := result.no_source_with_quarters hε (Or.inr pairs)
  have lower := result.top_donation_weight hε pairs noSource
  have upper := (result.consumed_feasible feasible).paper_weight_bound hε (topWeight ε) (Or.inl rfl)
  have partition := starting_class_partition result.final.tag
  have empty := no_empty_count none
  have noBig : tagCount result.final.tag .quarterBig = 0 := by
    rcases result.history.priority with zero | zero
    · omega
    · exact zero
  omega

theorem firstFit_threshold_upper {ε : ℝ} (hε : Admissible ε) (m : ℕ) :
    (3 + ε) / (4 - 2 * ε) * (m : ℝ) + 4 ≤ (4 : ℝ) / 5 * m + 4 := by
  have denominator : 0 < 4 - 2 * ε := by linarith [hε.2]
  have fraction : (3 + ε) / (4 - 2 * ε) ≤ (4 : ℝ) / 5 := by
    apply (div_le_iff₀ denominator).mpr
    linarith [hε.2]
  have product := mul_le_mul_of_nonneg_right fraction (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith

theorem Result.dense_of_no_low_pairs_empty {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (large : 115 ≤ m)
    (low : count result.final.tag Tag.lowStart = 0) (pairs : tagCount result.final.tag .quarterTwo = 0)
    (none : ¬∃ b, result.final.tag b = .empty) :
    (3 + ε) / (4 - 2 * ε) * (m : ℝ) + 4 ≤ count result.final.tag Tag.completeBin := by
  have partition := starting_class_partition result.final.tag
  have empty := no_empty_count none
  have quarters := result.quarterBig_bound
  have exceptions := result.middle_exceptions
  have dense : m ≤ count result.final.tag Tag.completeBin + 19 := by omega
  have realDense : (m : ℝ) ≤ count result.final.tag Tag.completeBin + 19 := by exact_mod_cast dense
  have bins : (115 : ℝ) ≤ m := by exact_mod_cast large
  have threshold := firstFit_threshold_upper hε m
  linarith

theorem Result.no_empty_terminal_cases {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input) (large : 16000 ≤ m)
    (beforeTrigger : ¬Trigger ε result.final) (none : ¬∃ b, result.final.tag b = .empty) :
    (result.consumed.map (topWeight ε)).sum = 4 * m ∨
      (count result.final.tag Tag.lowStart = 0 ∧ tagCount result.final.tag .quarterTwo = 0 ∧
        (3 + ε) / (4 - 2 * ε) * (m : ℝ) + 4 ≤ count result.final.tag Tag.completeBin) := by
  have low : count result.final.tag Tag.lowStart = 0 := by
    by_contra positive
    exact none (result.has_empty_of_lowStart hε large (Nat.pos_of_ne_zero positive) beforeTrigger)
  by_cases pairs : 0 < tagCount result.final.tag .quarterTwo
  · exact Or.inl (result.top_saturated_of_pairs_no_low_empty hε feasible low none pairs)
  · have zero : tagCount result.final.tag .quarterTwo = 0 := by omega
    exact Or.inr ⟨low, zero, result.dense_of_no_low_pairs_empty hε (by omega) low zero none⟩

end BinStretching.Starting
