module

public import BinStretching.StartingQuarterExceptions

/-! # The counted-volume trigger gives the actual fill-up budget -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

def Tag.fillUpUnused : Tag → Bool
  | .empty | .small | .quarterOne | .quarterTwo => true
  | _ => false

def unusedBins {m : ℕ} (s : State m) : Finset (Fin m) := selected s.tag Tag.fillUpUnused

theorem class_count_partition {m : ℕ} (s : State m) :
    m = count s.tag Tag.completeBin + tagCount s.tag .quarterBig + count s.tag Tag.exceptional + (unusedBins s).card := by
  rw [unusedBins, selected_card]
  simp only [tagCount, count, ← Finset.sum_add_distrib]
  have eq : ∀ b : Fin m, (if (s.tag b).completeBin then 1 else 0) + (if s.tag b == .quarterBig then 1 else 0) +
      (if (s.tag b).exceptional then 1 else 0) + (if (s.tag b).fillUpUnused then 1 else 0) = 1 := by
    intro b; cases s.tag b <;> decide
  simp only [eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem counted_trigger_budget {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (quarterExceptions : Finset (Fin m)) (k : ℝ)
    (trigger : (3 + ε) * (m : ℝ) + ((count s.tag Tag.completeBin : ℝ) + (tagCount s.tag .quarterBig : ℝ) + k) * (9 - ε) ≤
      ∑ b, countedBin ε s quarterExceptions b) :
    (12 * (m : ℝ) - xs.sum) + (∑ b, ignoredBin ε s quarterExceptions b) ≤
      ((unusedBins s).card - k + (count s.tag Tag.exceptional : ℝ)) * (9 - ε) := by
  have total := accounting_total ready quarterExceptions
  have partition := class_count_partition s
  have partitionReal : (m : ℝ) = (count s.tag Tag.completeBin : ℝ) + (tagCount s.tag .quarterBig : ℝ) +
      (count s.tag Tag.exceptional : ℝ) + ((unusedBins s).card : ℝ) := by exact_mod_cast partition
  have foundation := fillUp_foundation ε m (count s.tag Tag.completeBin) (tagCount s.tag .quarterBig) k
    (∑ b, countedBin ε s quarterExceptions b) (∑ b, ignoredBin ε s quarterExceptions b) (12 * (m : ℝ) - xs.sum)
    (by linarith) trigger
  have eq : (m : ℝ) - (count s.tag Tag.completeBin : ℝ) - (tagCount s.tag .quarterBig : ℝ) - k =
      ((unusedBins s).card : ℝ) - k + (count s.tag Tag.exceptional : ℝ) := by linarith
  rw [eq] at foundation
  exact foundation

theorem initialCredit_budget {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (history : HistoryInvariant ε xs s)
    (exactBins : ExactBins s) (hε : Admissible ε) (quarterExceptions : Finset (Fin m))
    (trigger : (3 + ε) * (m : ℝ) + ((count s.tag Tag.completeBin : ℝ) + (tagCount s.tag .quarterBig : ℝ) + 100) * (9 - ε) ≤
      ∑ b, countedBin ε s quarterExceptions b) :
    (12 * (m : ℝ) - xs.sum) + (∑ b, (initialCredit history.state.ready exactBins hε quarterExceptions).ignored b) ≤
      (((unusedBins s).card : ℝ) - 100 + 4) * (9 - ε) := by
  have budget := counted_trigger_budget history.state.ready quarterExceptions 100 trigger
  have exceptions := exceptional_bound history.state.middle history.nice
  have exceptionReal : (count s.tag Tag.exceptional : ℝ) ≤ 4 := by exact_mod_cast exceptions
  change (12 * (m : ℝ) - xs.sum) + (∑ b, ignoredBin ε s quarterExceptions b) ≤ _
  nlinarith [hε.2]

end BinStretching.Starting
