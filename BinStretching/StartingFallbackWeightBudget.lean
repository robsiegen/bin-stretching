module

public import BinStretching.StartingFallbackCore

/-! # The global big-weight deficit has only three exceptional sources -/

@[expose] public section

namespace BinStretching.Starting.Fallback

open scoped BigOperators

theorem Core.base_weight {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (b : Fin m) :
    4 ≤ ((s.raw.virtual b).map (bigWeight ε)).sum +
      2 * ((if (s.raw.tag b).half then 1 else 0) + (if s.raw.tag b == Tag.large then 1 else 0) +
        (if s.raw.tag b == Tag.niceOne then 1 else 0)) := by
  have two := core.bin_two hε b
  by_cases half : (s.raw.tag b).half = true
  · simp only [half, ite_true]; omega
  · have notHalf := Bool.eq_false_iff.mpr half
    by_cases large : s.raw.tag b = .large
    · simp [large, Tag.half] at *; omega
    · by_cases nice : s.raw.tag b = .niceOne
      · simp [nice, Tag.half] at *; omega
      · have four := core.bin_four hε b notHalf large nice
        simpa [notHalf, large, nice] using four

theorem Core.weight_budget {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) :
    4 * m ≤ (past.map (bigWeight ε)).sum +
      2 * (count s.raw.tag Tag.half + tagCount s.raw.tag .large + tagCount s.raw.tag .niceOne) := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun b _ => core.base_weight hε b)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm m 4,
    Finset.sum_add_distrib, ← Finset.mul_sum, count, tagCount, core.ledger.virtual_weight] using bound

theorem Core.surplus_budget {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (b : Fin m)
    (surplus : 6 ≤ ((s.raw.virtual b).map (bigWeight ε)).sum) :
    4 * m + 2 ≤ (past.map (bigWeight ε)).sum +
      2 * (count s.raw.tag Tag.half + tagCount s.raw.tag .large + tagCount s.raw.tag .niceOne) := by
  have perBin : ∀ a : Fin m, 4 + (if a = b then 2 else 0) ≤ ((s.raw.virtual a).map (bigWeight ε)).sum +
      2 * ((if (s.raw.tag a).half then 1 else 0) + (if s.raw.tag a == Tag.large then 1 else 0) +
        (if s.raw.tag a == Tag.niceOne then 1 else 0)) := by
    intro a
    by_cases same : a = b
    · subst a; simp only [ite_true]; omega
    · simpa only [same, ite_false, add_zero] using core.base_weight hε a
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun a _ => perBin a)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm m 4, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum,
    count, tagCount, core.ledger.virtual_weight] using bound

def Supported {m : ℕ} (ε : ℝ) (past : List ℝ) (s : State m) : Prop :=
  0 < tagCount s.raw.tag .niceOne ∨ 4 * m ≤ (past.map (bigWeight ε)).sum + 2 ∨
    4 * m ≤ (past.map (largeWeight ε)).sum + 2

theorem Supported.ofResult {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) (hε : Admissible ε)
    (empty : ¬∃ b, result.final.tag b = .empty) (low : count result.final.tag Tag.lowStart = 0)
    (pairs : tagCount result.final.tag .quarterTwo = 0) : Supported ε result.consumed (ofStarting result.final) := by
  by_cases nice : 0 < tagCount result.final.tag .niceOne
  · exact Or.inl nice
  · have none : tagCount result.final.tag .niceOne = 0 := by omega
    have partition := blocking_class_partition result.final.tag
    have noEmpty := no_empty_count empty
    have all : count result.final.tag Tag.topBlockedWithoutPair = m := by omega
    rcases result.blocking_weight hε with big | large
    · exact Or.inr (Or.inl (by simpa only [all] using big))
    · exact Or.inr (Or.inr (by simpa only [all] using large))

theorem Core.blocking_budget {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (support : Supported ε past s) :
    4 * (m - tagCount s.raw.tag .niceOne) ≤ (past.map (bigWeight ε)).sum + 2 ∨
      4 * (m - tagCount s.raw.tag .niceOne) ≤ (past.map (largeWeight ε)).sum + 2 := by
  rcases support with nice | big | large
  · have budget := core.weight_budget hε
    have half := core.middle.1
    have singleLarge := core.middle.2
    left; omega
  · left; omega
  · right; omega

theorem Core.supported_of_noNice_surplus {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (none : tagCount s.raw.tag .niceOne = 0)
    (b : Fin m) (six : 6 ≤ ((s.raw.virtual b).map (bigWeight ε)).sum) : Supported ε past s := by
  have budget := core.surplus_budget hε b six
  have half := core.middle.1
  have large := core.middle.2
  right; left; omega

theorem Core.supported_of_one_deficit {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (none : tagCount s.raw.tag .niceOne = 0)
    (few : count s.raw.tag Tag.half + tagCount s.raw.tag .large ≤ 1) : Supported ε past s := by
  have budget := core.weight_budget hε
  right; left; omega

end BinStretching.Starting.Fallback
