module

public import BinStretching.StartingOrigins
public import BinStretching.InitialCreditAllocation

/-! # Counted and ignored volume of an actual starting-phase packing

This is the manuscript's accounting after virtual swaps. The exceptional
quarter set is a parameter here; its bounded construction is separate.
Assigned volumes sum to the physical volume, so none is created by the
accounting. Quarter-pair and source credit is backed by physical contents.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def countedBin {m : ℕ} (ε : ℝ) (s : State m) (quarterExceptions : Finset (Fin m)) (b : Fin m) : ℝ :=
  match s.tag b with
  | .small => if LowSmall ε s b then 0 else s.assigned b
  | .quarterOne => if b ∈ quarterExceptions then 3 - 3 * ε else s.assigned b
  | .quarterTwo => 6 - 6 * ε
  | .quarterBig | .quarterOneFive => originalQuarter ε s b + (9 - ε)
  | .halfBare | .halfSmall | .halfQuarter | .large | .niceOne | .niceTwo => 0
  | _ => s.assigned b

noncomputable def ignoredBin {m : ℕ} (ε : ℝ) (s : State m) (quarterExceptions : Finset (Fin m)) (b : Fin m) : ℝ :=
  s.assigned b - countedBin ε s quarterExceptions b

theorem countedBin_bounds {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (exactBins : ExactBins s) (hε : Admissible ε) (quarterExceptions : Finset (Fin m)) (b : Fin m) :
    0 ≤ countedBin ε s quarterExceptions b ∧ countedBin ε s quarterExceptions b ≤ s.assigned b := by
  have nonneg := ready.account.1 b
  have contents := ready.contents b
  cases tag : s.tag b <;> simp only [countedBin, tag]
  all_goals try exact ⟨le_rfl, nonneg⟩
  all_goals try exact ⟨nonneg, le_rfl⟩
  · split_ifs
    · exact ⟨le_rfl, nonneg⟩
    · exact ⟨nonneg, le_rfl⟩
  · split_ifs
    · have exactBin := exactBins b (by simp [tag, Tag.exactContents])
      rw [tag] at contents
      have level := contents.quarterOne_level
      rw [exactBin.2, exactBin.1.sum_eq]
      constructor <;> linarith [level.1, hε.2]
    · exact ⟨nonneg, le_rfl⟩
  · have exactBin := exactBins b (by simp [tag, Tag.exactContents])
    rw [tag] at contents
    have level := contents.quarterTwo_level
    rw [exactBin.2, exactBin.1.sum_eq]
    constructor <;> linarith [level.1, hε.2]
  · exact originalQuarter_fits ready exactBins hε b (Or.inl tag)
  · exact originalQuarter_fits ready exactBins hε b (Or.inr tag)

theorem ignoredBin_nonneg {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (exactBins : ExactBins s) (hε : Admissible ε) (quarterExceptions : Finset (Fin m)) (b : Fin m) :
    0 ≤ ignoredBin ε s quarterExceptions b :=
  sub_nonneg.mpr (countedBin_bounds ready exactBins hε quarterExceptions b).2

theorem accounting_total {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (quarterExceptions : Finset (Fin m)) :
    (∑ b, countedBin ε s quarterExceptions b) + (∑ b, ignoredBin ε s quarterExceptions b) = xs.sum := by
  rw [← Finset.sum_add_distrib]
  have pointwise : ∀ b, countedBin ε s quarterExceptions b + ignoredBin ε s quarterExceptions b = s.assigned b := by
    intro b; unfold ignoredBin; ring
  simp only [pointwise]
  exact ready.account.2.1.trans ready.physical.2.2

noncomputable def initialCredit {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (exactBins : ExactBins s) (hε : Admissible ε) (quarterExceptions : Finset (Fin m)) : RuleOne.Controller.InitialCredit m :=
  { ignored := ignoredBin ε s quarterExceptions
    firstUse := selected s.tag (· == Tag.quarterTwo)
    sources := selected s.tag (· == Tag.quarterOneFive)
    nonneg := ignoredBin_nonneg ready exactBins hε quarterExceptions
    separate := by
      apply Finset.disjoint_left.mpr
      intro b first second
      have pair : s.tag b = .quarterTwo := by simpa [selected] using first
      have source : s.tag b = .quarterOneFive := by simpa [selected] using second
      rw [pair] at source; contradiction
    unit := by
      intro b member
      have source : s.tag b = .quarterOneFive := by simpa [selected] using member
      simpa only [ignoredBin, countedBin, source] using originalQuarter_source_unit ready exactBins hε b source }

theorem initialCredit_first_pair {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (exactBins : ExactBins s) (hε : Admissible ε) (quarterExceptions : Finset (Fin m)) (b : Fin m)
    (pair : s.tag b = .quarterTwo) :
    (s.physical b).sum - (initialCredit ready exactBins hε quarterExceptions).first b = 6 - 6 * ε := by
  have exactBin := exactBins b (by simp [pair, Tag.exactContents])
  simp [RuleOne.Controller.InitialCredit.first, initialCredit, selected, pair, ignoredBin, countedBin, exactBin.2]

end BinStretching.Starting
