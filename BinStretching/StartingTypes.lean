module

public import BinStretching.Weights

/-! # Starting-phase item types and bin labels

The two small size intervals share a packing type. Bin labels retain the
quarter ancestry needed for matching and for temporary half-bin departures.
-/

@[expose] public section

namespace BinStretching.Starting

inductive ItemKind
  | small | quarter | nice | half | large | big | top
  deriving DecidableEq, Repr

def ItemKind.Range (ε x : ℝ) : ItemKind → Prop
  | .small => x ≤ 3 - 3 * ε ∨ 4 - 4 * ε < x ∧ x ≤ 5 + ε
  | .quarter => 3 - 3 * ε < x ∧ x ≤ 4 - 4 * ε
  | .nice => 5 + ε < x ∧ x ≤ 6 - 2 * ε
  | .half => 6 - 2 * ε < x ∧ x ≤ 6 + 2 * ε
  | .large => 6 + 2 * ε < x ∧ x ≤ 9 - ε
  | .big => 9 - ε < x ∧ x ≤ 10 + 6 * ε
  | .top => 10 + 6 * ε < x

noncomputable def classify (ε x : ℝ) : ItemKind :=
  if x ≤ 3 - 3 * ε then .small else
  if x ≤ 4 - 4 * ε then .quarter else
  if x ≤ 5 + ε then .small else
  if x ≤ 6 - 2 * ε then .nice else
  if x ≤ 6 + 2 * ε then .half else
  if x ≤ 9 - ε then .large else
  if x ≤ 10 + 6 * ε then .big else .top

theorem classify_range (ε x : ℝ) :
    (classify ε x).Range ε x := by
  unfold classify
  split_ifs <;> simp_all [ItemKind.Range]

theorem ItemKind.Range.small_upper {ε x : ℝ} (hε : Admissible ε)
    (h : ItemKind.small.Range ε x) : x ≤ 5 + ε := by
  rcases h with h | h <;> linarith [hε.1]

theorem ItemKind.Range.quarter_positive {ε x : ℝ}
    (h : ItemKind.quarter.Range ε x) : 0 < x := by
  obtain ⟨hl, hu⟩ := h
  linarith

inductive Tag
  | empty | small | quarterOne | quarterTwo | quarterBig | quarterOneFive | quarterTwoFive
  | halfBare | halfSmall | halfQuarter | large | niceOne | niceTwo | niceThree | complete | frozen
  deriving DecidableEq, Repr

def Tag.q1 : Tag → Bool
  | .quarterOne | .quarterBig | .quarterOneFive => true
  | _ => false

def Tag.q2 : Tag → Bool
  | .quarterTwo | .quarterTwoFive => true
  | _ => false

def Tag.half : Tag → Bool
  | .halfBare | .halfSmall | .halfQuarter => true
  | _ => false

def Tag.exceptional : Tag → Bool
  | .halfBare | .halfSmall | .halfQuarter | .large | .niceOne | .niceTwo => true
  | _ => false

def Tag.completeBin : Tag → Bool
  | .complete | .frozen | .quarterOneFive | .quarterTwoFive | .niceThree => true
  | _ => false

def Tag.availableComplete : Tag → Bool
  | .complete | .quarterOneFive | .quarterTwoFive | .niceThree => true
  | _ => false

def Tag.regular : Tag → Bool
  | .empty | .complete | .frozen => false
  | _ => true

def niceAllowed : Tag → ItemKind → Bool
  | .halfBare, .nice | .halfSmall, .nice | .halfQuarter, .nice | .large, .nice => false
  | .niceOne, .half | .niceOne, .large | .niceTwo, .half | .niceTwo, .large => false
  | _, _ => true

end BinStretching.Starting
