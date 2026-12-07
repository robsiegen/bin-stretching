module

public import BinStretching.StartingBetaOrder

/-! # The finite initial beta geometry, including all marked quarter deficiencies -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def markedSingles {m : ℕ} (ε : ℝ) (s : State m) : Finset (Fin m) :=
  originalMarks ε s ∩ selected s.tag Tag.q1

@[simp] theorem mem_markedSingles {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) :
    b ∈ markedSingles ε s ↔ b ∈ originalMarks ε s ∧ (s.tag b).q1 = true := by
  simp [markedSingles, selected]

theorem accountingLevel_beta_lower {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε)
    (nonempty : (fillUpClasses ε s).marked.Nonempty)
    (betaLower : 4 - 4 * ε ≤ (fillUpClasses ε s).betaInitial) (b : Fin m) :
    (if (s.tag b).regular then (fillUpClasses ε s).betaInitial else 0) -
      (if b ∈ originalMarks ε s then (fillUpClasses ε s).betaInitial - (4 - 4 * ε) else 0) -
      (if b ∈ markedSingles ε s then 1 - ε else 0) +
      (if (s.tag b).q2 then (6 - 6 * ε) - (fillUpClasses ε s).betaInitial else 0) ≤
      if (s.tag b).regular then accountingLevel ε s b else 0 := by
  by_cases pair : (s.tag b).q2 = true
  · have bounds := accountingLevel_pair (ε := ε) b pair
    have noSingle : (s.tag b).q1 ≠ true := by cases tag : s.tag b <;> simp_all [Tag.q1, Tag.q2]
    have noMarked : b ∉ markedSingles ε s := by simp [mem_markedSingles, noSingle]
    simp only [pair, bounds.1, bounds.2, noMarked, ite_true, ite_false, sub_zero]
    split_ifs <;> linarith
  by_cases regular : (s.tag b).regular = true
  · simp only [pair, regular, Bool.false_eq_true, ite_true, ite_false, add_zero]
    by_cases marked : b ∈ originalMarks ε s
    · simp only [marked, ite_true]
      by_cases single : (s.tag b).q1 = true
      · have member : b ∈ markedSingles ε s := (mem_markedSingles _ _ _).mpr ⟨marked, single⟩
        simp only [member, ite_true]
        linarith [(accountingLevel_single ready b single).2.1]
      · have no : b ∉ markedSingles ε s := by simp [mem_markedSingles, single]
        simp only [no, ite_false, sub_zero]
        linarith [accountingLevel_other_lower hε b regular single]
    · have no : b ∉ markedSingles ε s := by simp [mem_markedSingles, marked]
      simpa only [marked, no, ite_false, sub_zero] using
        unmarked_accounting_lower_nonempty ready hε nonempty b regular marked
  · have unmarked : b ∉ originalMarks ε s := fun marked => regular (originalMarks_regular ε s b marked)
    have no : b ∉ markedSingles ε s := by simp [mem_markedSingles, unmarked]
    simp only [pair, regular, unmarked, no, Bool.false_eq_true, ite_false, sub_zero, add_zero, le_refl]

theorem Result.beta_volume_bound {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε)
    (positive : 0 < tagCount result.final.tag .empty)
    (enough : tagCount result.final.tag .empty ≤ count result.final.tag Tag.regular)
    (betaLower : 4 - 4 * ε ≤ (fillUpClasses ε result.final).betaInitial) :
    (fillUpClasses ε result.final).betaInitial * count result.final.tag Tag.regular -
      3 / 2 * ((fillUpClasses ε result.final).betaInitial - (4 - 4 * ε)) * tagCount result.final.tag .empty - 15 ≤
      regularLevelSum ε result.final := by
  have nonempty : (fillUpClasses ε result.final).marked.Nonempty := by
    rw [← Finset.card_pos, fillUpClasses_marked_count, min_eq_left enough]
    exact positive
  have total := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    accountingLevel_beta_lower result.history.state.ready hε nonempty betaLower b)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_tag_weight,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    originalMarks_count, min_eq_left enough] at total
  have countSingles : (markedSingles ε result.final).card ≤ count result.final.tag Tag.q1 := by
    exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (selected_card _ _)
  have countMarked : (markedSingles ε result.final).card ≤ tagCount result.final.tag .empty := by
    have bound := Finset.card_le_card (Finset.inter_subset_left (s₁ := originalMarks ε result.final)
      (s₂ := selected result.final.tag Tag.q1))
    rw [originalMarks_count, min_eq_left enough] at bound
    exact bound
  have balance : ((markedSingles ε result.final).card : ℝ) ≤ 2 * count result.final.tag Tag.q2 + 15 := by
    exact_mod_cast countSingles.trans result.quarter_count_bounds.2
  have markedReal : ((markedSingles ε result.final).card : ℝ) ≤ tagCount result.final.tag .empty := by
    exact_mod_cast countMarked
  have cap := fillUpClasses_beta_bound result.final hε
  have pairsPaid := mul_le_mul_of_nonneg_right balance
    (show 0 ≤ (6 - 6 * ε) - (fillUpClasses ε result.final).betaInitial by linarith)
  have marksPaid := mul_le_mul_of_nonneg_right markedReal (sub_nonneg.mpr betaLower)
  unfold regularLevelSum
  nlinarith [hε.1]

theorem Checkpoint.beta_geometry {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (hε : Admissible ε)
    (low : 0 < count checkpoint.final.tag Tag.lowStart)
    (positive : 0 < tagCount checkpoint.final.tag .empty)
    (enough : tagCount checkpoint.final.tag .empty ≤ count checkpoint.final.tag Tag.regular)
    (betaLower : 4 - 4 * ε ≤ (fillUpClasses ε checkpoint.final).betaInitial) :
    (fillUpClasses ε checkpoint.final).betaInitial *
      ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete - 5 / 2 * tagCount checkpoint.final.tag .empty) +
      (6 - 6 * ε) * tagCount checkpoint.final.tag .empty ≤
      (3 + ε) * ((m : ℝ) - count checkpoint.final.tag Tag.heavyComplete) + 1007 := by
  have lower := checkpoint.prefixResult.beta_volume_bound hε positive enough betaLower
  have upper := checkpoint.accounting_level_budget hε low
  change (fillUpClasses ε checkpoint.final).betaInitial * count checkpoint.final.tag Tag.regular -
    3 / 2 * ((fillUpClasses ε checkpoint.final).betaInitial - (4 - 4 * ε)) * tagCount checkpoint.final.tag .empty - 15 ≤
    regularLevelSum ε checkpoint.final at lower
  have partition : (count checkpoint.final.tag Tag.regular : ℝ) + count checkpoint.final.tag Tag.heavyComplete +
      tagCount checkpoint.final.tag .empty = m := by exact_mod_cast regular_heavy_empty_partition checkpoint.final.tag
  have regularCount : (count checkpoint.final.tag Tag.regular : ℝ) =
      (m : ℝ) - count checkpoint.final.tag Tag.heavyComplete - tagCount checkpoint.final.tag .empty := by linarith
  rw [regularCount] at lower
  nlinarith

end BinStretching.Starting
