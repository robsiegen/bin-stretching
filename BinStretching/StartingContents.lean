module

public import BinStretching.StartingTypes
public import BinStretching.VolumeAccounting

/-! # Contents and volume certificates of starting-phase classes

The quarter-five certificates retain the original quarter item and the
order of the defining arrivals. Later insertions preserve the certificates.
-/

@[expose] public section

namespace BinStretching.Starting

inductive SingleFive (ε q : ℝ) : List ℝ → Prop
  | top (x : ℝ) (size : 10 + 6 * ε < x) : SingleFive ε q [x, q]
  | bigExtra (b x : ℝ) (big : ItemKind.big.Range ε b) (weighted : 3 - 3 * ε < x) :
      SingleFive ε q [x, b, q]
  | halves (h x : ℝ) (half : ItemKind.half.Range ε h) (above : 6 - 2 * ε < x) :
      SingleFive ε q [x, h, q]
  | halfFirst (h x : ℝ) (half : ItemKind.half.Range ε h) (above : 6 - 2 * ε < x) :
      SingleFive ε q [x, q, h]
  | more {xs : List ℝ} (previous : SingleFive ε q xs) (x : ℝ) (nonneg : 0 ≤ x) :
      SingleFive ε q (x :: xs)

inductive PairFive (ε q r : ℝ) : List ℝ → Prop
  | dominant (x : ℝ) (size : 9 - ε < x) : PairFive ε q r [x, r, q]
  | more {xs : List ℝ} (previous : PairFive ε q r xs) (x : ℝ) (nonneg : 0 ≤ x) :
      PairFive ε q r (x :: xs)

theorem SingleFive.rest_volume {ε q : ℝ} {xs : List ℝ} (h : SingleFive ε q xs)
    (hε : Admissible ε) : q + (10 + 6 * ε) < xs.sum := by
  induction h with
  | top x size => simp only [List.sum_cons, List.sum_nil]; linarith
  | bigExtra b x big weighted =>
    obtain ⟨hb, _⟩ := big
    simp only [List.sum_cons, List.sum_nil]
    linarith [hε.2]
  | halves h x half above | halfFirst h x half above =>
    obtain ⟨hh, _⟩ := half
    simp only [List.sum_cons, List.sum_nil]
    linarith [hε.2]
  | more previous x nonneg ih => simp only [List.sum_cons]; linarith

theorem SingleFive.volume {ε q : ℝ} {xs : List ℝ} (h : SingleFive ε q xs)
    (hε : Admissible ε) (quarter : ItemKind.quarter.Range ε q) :
    13 + 3 * ε < xs.sum := by
  have rest := h.rest_volume hε
  have lower := quarter.1
  linarith

theorem SingleFive.source_credit {ε q : ℝ} {xs : List ℝ} (h : SingleFive ε q xs)
    (hε : Admissible ε) : 1 ≤ xs.sum - (q + (9 - ε)) := by
  have rest := h.rest_volume hε
  linarith [hε.1]

theorem PairFive.volume {ε q r : ℝ} {xs : List ℝ} (h : PairFive ε q r xs)
    (quarter : ItemKind.quarter.Range ε q) (other : ItemKind.quarter.Range ε r) :
    15 - 7 * ε < xs.sum := by
  induction h with
  | dominant x size =>
    simp only [List.sum_cons, List.sum_nil]
    linarith [quarter.1, other.1]
  | more previous x nonneg ih => simp only [List.sum_cons]; linarith

def LargeComplete (ε : ℝ) (xs : List ℝ) : Prop :=
  4 ≤ (xs.map (bigWeight ε)).sum ∧
    ((∃ x ∈ xs, 6 < x) ∨ 2 ≤ (xs.filter fun x => decide (6 - 2 * ε < x)).length)

def SmallContents (ε : ℝ) (xs : List ℝ) : Prop :=
  xs ≠ [] ∧ (∀ x ∈ xs, ItemKind.small.Range ε x) ∧ xs.sum ≤ 6 - 6 * ε

def Contents (ε : ℝ) : Tag → List ℝ → Prop
  | .empty, xs => xs = []
  | .small, xs => SmallContents ε xs
  | .quarterOne, xs => ∃ q, ItemKind.quarter.Range ε q ∧ xs = [q]
  | .quarterTwo, xs => ∃ q r, ItemKind.quarter.Range ε q ∧ ItemKind.quarter.Range ε r ∧ xs = [r, q]
  | .quarterBig, xs => ∃ q b, ItemKind.quarter.Range ε q ∧ ItemKind.big.Range ε b ∧ xs = [b, q]
  | .quarterOneFive, xs => ∃ q, ItemKind.quarter.Range ε q ∧ SingleFive ε q xs
  | .quarterTwoFive, xs => ∃ q r, ItemKind.quarter.Range ε q ∧ ItemKind.quarter.Range ε r ∧ PairFive ε q r xs
  | .halfBare, xs => ∃ h, ItemKind.half.Range ε h ∧ xs = [h]
  | .halfSmall, xs => ∃ h smalls, ItemKind.half.Range ε h ∧ SmallContents ε smalls ∧ xs.Perm (h :: smalls)
  | .halfQuarter, xs => ∃ h q, ItemKind.half.Range ε h ∧ ItemKind.quarter.Range ε q ∧ (xs = [h, q] ∨ xs = [q, h])
  | .large, xs => ∃ x, ItemKind.large.Range ε x ∧ xs = [x]
  | .niceOne, xs => ∃ x, ItemKind.nice.Range ε x ∧ xs = [x]
  | .niceTwo, xs => ∃ x y, ItemKind.nice.Range ε x ∧ ItemKind.nice.Range ε y ∧ xs = [y, x]
  | .niceThree, xs => ∃ x y z extra, ItemKind.nice.Range ε x ∧ ItemKind.nice.Range ε y ∧
      ItemKind.nice.Range ε z ∧ (∀ a ∈ extra, 0 ≤ a) ∧ xs = extra ++ [z, y, x]
  | .complete, xs | .frozen, xs => LargeComplete ε xs

theorem Contents.quarterOne_level {ε : ℝ} {xs : List ℝ} (h : Contents ε .quarterOne xs) :
    3 - 3 * ε < xs.sum ∧ xs.sum ≤ 4 - 4 * ε := by
  obtain ⟨q, size, rfl⟩ := h
  simpa [ItemKind.Range] using size

theorem Contents.quarterTwo_level {ε : ℝ} {xs : List ℝ} (h : Contents ε .quarterTwo xs) :
    6 - 6 * ε < xs.sum ∧ xs.sum ≤ 8 - 8 * ε := by
  obtain ⟨q, r, hq, hr, rfl⟩ := h
  simp only [List.sum_cons, List.sum_nil]
  constructor <;> linarith [hq.1, hq.2, hr.1, hr.2]

theorem Contents.quarterBig_level {ε : ℝ} {xs : List ℝ} (h : Contents ε .quarterBig xs) :
    12 - 4 * ε < xs.sum := by
  obtain ⟨q, b, hq, hb, rfl⟩ := h
  simp only [List.sum_cons, List.sum_nil]
  linarith [hq.1, hb.1]

theorem Contents.niceThree_level {ε : ℝ} {xs : List ℝ} (h : Contents ε .niceThree xs) :
    15 + 3 * ε < xs.sum := by
  obtain ⟨x, y, z, extra, hx, hy, hz, nonneg, rfl⟩ := h
  have positive := List.sum_nonneg nonneg
  simp only [List.sum_append, List.sum_cons, List.sum_nil]
  linarith [hx.1, hy.1, hz.1]

theorem matched_volume {ε : ℝ} {first second pair : List ℝ}
    (hfirst : Contents ε .quarterBig first) (hsecond : Contents ε .quarterBig second)
    (hpair : Contents ε .quarterTwoFive pair) :
    3 * (13 - 5 * ε) < first.sum + second.sum + pair.sum := by
  have firstVolume := hfirst.quarterBig_level
  have secondVolume := hsecond.quarterBig_level
  obtain ⟨q, r, hq, hr, pair⟩ := hpair
  have pairVolume := pair.volume hq hr
  linarith

end BinStretching.Starting
