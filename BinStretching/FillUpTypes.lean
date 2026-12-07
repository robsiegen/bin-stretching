module

public import BinStretching.FillUpStages
public import BinStretching.RuleOneMethods

/-! # The fill-up classifier and stage parameters

Threshold equality belongs to the range on its left, as in the paper.
The two small ranges remain distinct packing methods. Stage 1 has one
quarter and one large type; the split types are used only afterwards.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open FillUpStages

inductive ItemKind where
  | firstSmall | quarter | quarterMinus | quarterPlus | secondSmall
  | easy | large | largeMinus | largePlus | big | top
  deriving DecidableEq, Repr

noncomputable def betaTwo (ε β₀ : ℝ) : ℝ := max (4 - 4 * ε) (min β₀ ((9 - ε) / 2))

noncomputable def betaThree (ε β₀ : ℝ) : ℝ := max β₀ ((9 - ε) / 2)

noncomputable def beta (ε β₀ : ℝ) : Stage → ℝ
  | .one | .two => betaTwo ε β₀
  | .three | .four => betaThree ε β₀

noncomputable def quarterUpper (ε β : ℝ) : ℝ := min ((18 - 2 * ε - β) / 3) ((9 - ε) / 2)

noncomputable def classify (ε β : ℝ) (stage : Stage) (x : ℝ) : ItemKind := by
  classical
  exact if x ≤ (10 + 6 * ε) / 3 then .firstSmall
    else if x ≤ (9 - ε) / 2 then
      if stage = .one then .quarter
      else if x ≤ quarterUpper ε β then .quarterMinus else .quarterPlus
    else if x ≤ 5 + 3 * ε then .secondSmall
    else if x ≤ 6 + 2 * ε then .easy
    else if x ≤ 9 - ε then
      if stage = .one then .large
      else if x ≤ (18 - 2 * ε - β) / 2 then .largeMinus else .largePlus
    else if x ≤ 10 + 6 * ε then .big else .top

def ItemKind.range (ε β x : ℝ) (stage : Stage) : ItemKind → Prop
  | .firstSmall => 0 ≤ x ∧ x ≤ (10 + 6 * ε) / 3
  | .quarter => (10 + 6 * ε) / 3 < x ∧ x ≤ (9 - ε) / 2 ∧ stage = .one
  | .quarterMinus => (10 + 6 * ε) / 3 < x ∧ x ≤ quarterUpper ε β ∧ stage ≠ .one
  | .quarterPlus => quarterUpper ε β < x ∧ x ≤ (9 - ε) / 2 ∧ stage ≠ .one
  | .secondSmall => (9 - ε) / 2 < x ∧ x ≤ 5 + 3 * ε
  | .easy => 5 + 3 * ε < x ∧ x ≤ 6 + 2 * ε
  | .large => 6 + 2 * ε < x ∧ x ≤ 9 - ε ∧ stage = .one
  | .largeMinus => 6 + 2 * ε < x ∧ x ≤ (18 - 2 * ε - β) / 2 ∧ stage ≠ .one
  | .largePlus => (18 - 2 * ε - β) / 2 < x ∧ x ≤ 9 - ε ∧ stage ≠ .one
  | .big => 9 - ε < x ∧ x ≤ 10 + 6 * ε
  | .top => 10 + 6 * ε < x ∧ x ≤ 12

theorem classify_range (ε β : ℝ) (stage : Stage) (x : ℝ)
    (nonneg : 0 ≤ x) (bound : x ≤ 12) :
    (classify ε β stage x).range ε β x stage := by
  classical
  unfold classify
  split_ifs <;> simp_all [ItemKind.range, not_le]

theorem betaTwo_bounds {ε β₀ : ℝ} (hε : Admissible ε) :
    4 - 4 * ε ≤ betaTwo ε β₀ ∧ betaTwo ε β₀ ≤ (9 - ε) / 2 := by
  refine ⟨le_max_left _ _, max_le ?_ (min_le_right _ _)⟩
  linarith [hε.1]

theorem betaThree_bounds {ε β₀ : ℝ} (hε : Admissible ε) (upper : β₀ ≤ 6 - 6 * ε) :
    (9 - ε) / 2 ≤ betaThree ε β₀ ∧ betaThree ε β₀ ≤ 6 - 6 * ε := by
  refine ⟨le_max_right _ _, max_le upper ?_⟩
  linarith [hε.2]

theorem beta_bounds {ε β₀ : ℝ} (hε : Admissible ε) (upper : β₀ ≤ 6 - 6 * ε)
    (stage : Stage) : 4 - 4 * ε ≤ beta ε β₀ stage ∧ beta ε β₀ stage ≤ 6 - 6 * ε := by
  have h2 := betaTwo_bounds (β₀ := β₀) hε
  have h3 := betaThree_bounds hε upper
  have hlow : 4 - 4 * ε ≤ (9 - ε) / 2 := by linarith [hε.1]
  have hhigh : (9 - ε) / 2 ≤ 6 - 6 * ε := by linarith [hε.2]
  cases stage <;> first | exact ⟨h2.1, h2.2.trans hhigh⟩ | exact ⟨hlow.trans h3.1, h3.2⟩

theorem beta_increases {ε β₀ : ℝ} (hε : Admissible ε) : betaTwo ε β₀ ≤ betaThree ε β₀ :=
  (betaTwo_bounds hε).2.trans (le_max_right _ _)

theorem betaThree_branchA {ε β₀ : ℝ} (branch : β₀ ≤ (9 - ε) / 2) :
    betaThree ε β₀ = (9 - ε) / 2 := max_eq_right branch

theorem betaThree_branchB {ε β₀ : ℝ} (branch : (9 - ε) / 2 < β₀) :
    betaThree ε β₀ = β₀ := max_eq_left branch.le

theorem quarterUpper_antitone (ε : ℝ) : Antitone (quarterUpper ε) := by
  intro a b hab
  exact min_le_min (by linarith) le_rfl

theorem quarterUpper_eq {ε β : ℝ} (_hε : Admissible ε) (small : β ≤ (9 - ε) / 2) :
    quarterUpper ε β = (9 - ε) / 2 := by
  apply min_eq_right
  linarith

theorem no_quarterPlus {ε β x : ℝ} {stage : Stage} (hε : Admissible ε)
    (small : β ≤ (9 - ε) / 2) : classify ε β stage x ≠ .quarterPlus := by
  classical
  simp only [classify, quarterUpper_eq hε small]
  split_ifs <;> simp_all

def ItemKind.triesRemoved : ItemKind → Bool
  | .firstSmall | .quarter | .quarterMinus => true
  | _ => false

def ItemKind.ff : ItemKind → Option RuleOne.FFKind
  | .firstSmall => some .firstSmall
  | .secondSmall => some .secondSmall
  | .easy => some .easy
  | .quarter => some .quarter
  | .quarterMinus => some .quarterMinus
  | _ => none

def ItemKind.hard (stage : Stage) : ItemKind → Option RuleOne.HardKind
  | .quarterPlus => some .quarterPlus
  | .largeMinus => some .largeMinus
  | .largePlus => some (if stage = .two then .largePlusBefore else .largePlusAfter)
  | _ => none

end BinStretching.FillUpPolicy
