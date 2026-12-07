module

public import BinStretching.StartingFreshInvariant

/-! # Eight initially empty bins force a large-weight contradiction once filled -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem blocking_class_partition {m : ℕ} (tags : Partition m) :
    count tags Tag.topBlockedWithoutPair + tagCount tags .niceOne + tagCount tags .empty +
      count tags Tag.lowStart + tagCount tags .quarterTwo = m := by
  simp only [count, tagCount, ← Finset.sum_add_distrib]
  have point : ∀ b : Fin m,
      (if (tags b).topBlockedWithoutPair then 1 else 0) + (if tags b == .niceOne then 1 else 0) +
      (if tags b == .empty then 1 else 0) + (if (tags b).lowStart then 1 else 0) +
      (if tags b == .quarterTwo then 1 else 0) = (1 : ℕ) := by
    intro b; cases tags b <;> decide
  simp only [point, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem fresh_complete_card {m : ℕ} {ε : ℝ} {s : State m}
    (bins : Finset (Fin m)) (many : 8 ≤ bins.card) (fresh : ∀ b ∈ bins, FreshBin ε s b)
    (empty : tagCount s.tag .empty = 0) (exceptions : count s.tag Tag.exceptional ≤ 4) :
    4 ≤ (bins.filter (fun b => (s.tag b).completeBin = true)).card := by
  classical
  have subset : bins.filter (fun b => ¬(s.tag b).completeBin = true) ⊆ selected s.tag Tag.exceptional := by
    intro b member
    have inside := Finset.mem_filter.mp member
    have shape := (fresh b inside.1).1
    have notEmpty := (tagCount_zero_iff s.tag _).mp empty b
    simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
    cases tag : s.tag b <;> simp_all [Tag.fresh, Tag.completeBin, Tag.exceptional]
  have count := Finset.card_le_card subset
  rw [selected_card] at count
  have split := Finset.card_filter_add_card_filter_not (s := bins) (fun b => (s.tag b).completeBin = true)
  omega

theorem Result.fresh_reserve_contradiction {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (bins : Finset (Fin m)) (many : 8 ≤ bins.card) (fresh : ∀ b ∈ bins, FreshBin ε result.final b)
    (empty : tagCount result.final.tag .empty = 0) (low : count result.final.tag Tag.lowStart = 0)
    (pairs : tagCount result.final.tag .quarterTwo = 0)
    (noSix : ∀ b, ((result.final.virtual b).map (bigWeight ε)).sum < 6) : False := by
  classical
  let heavy := bins.filter (fun b => (result.final.tag b).completeBin = true)
  have enough : 4 ≤ heavy.card := fresh_complete_card bins many fresh empty result.middle_exceptions
  have point : ∀ b, (result.final.tag b).largeUnits + (if b ∈ heavy then 4 else 0) ≤
      ((result.final.virtual b).map (largeWeight ε)).sum := by
    intro b
    by_cases member : b ∈ heavy
    · have inside := Finset.mem_filter.mp member
      have weight := (fresh b inside.1).2 inside.2
      have baseline : (result.final.tag b).largeUnits ≤ 4 := by cases result.final.tag b <;> decide
      simp only [member, ite_true]
      omega
    · simp only [member, ite_false, Nat.add_zero]
      exact Contents.large_units hε result.history.state.ready.contents (result.large_weight_invariant hε) b
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun b _ => point b)
  have indicator : (∑ b : Fin m, if b ∈ heavy then 4 else 0) = 4 * heavy.card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [Finset.sum_add_distrib, indicator, result.virtual_weight] at sum
  have noThree : tagCount result.final.tag .niceThree = 0 := by
    apply (tagCount_zero_iff _ _).mpr
    intro b triple
    have weight := (result.history.state.ready.contents b).big_units hε
    rw [triple] at weight
    change 6 ≤ ((result.final.virtual b).map (bigWeight ε)).sum at weight
    have bound := noSix b
    omega
  have ledger := large_units_count result.final.tag
  have partition := blocking_class_partition result.final.tag
  have nice := result.history.nice.1
  have pending := pendingNice_decomposition result.final.tag
  have half := result.history.state.middle.1
  have upper := (result.consumed_feasible feasible).paper_weight_bound hε (largeWeight ε) (Or.inr (Or.inr rfl))
  omega

end BinStretching.Starting
