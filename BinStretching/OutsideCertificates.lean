module

public import BinStretching.PackingContents
public import BinStretching.QuotaGroups

/-!
# Completed outside-bin certificates using actual items

A certificate names a sublist of physical contents, so repeated equal
items are counted separately and extra items from other types are allowed.
It records one of the paper's six outside completion cases. All cases
imply the required new-item load and survive later insertions.
-/

@[expose] public section

namespace BinStretching

inductive OutsideCertificate (ε : ℝ) (contents : List ℝ) : Prop
  | top (x : ℝ) (member : x ∈ contents) (large : 10 + 6 * ε ≤ x)
  | easy (items : List ℝ) (sublist : List.Sublist items contents) (count : 2 ≤ items.length)
      (sizes : ∀ x ∈ items, 5 + 3 * ε ≤ x)
  | quarterMinus (items : List ℝ) (sublist : List.Sublist items contents) (count : 3 ≤ items.length)
      (sizes : ∀ x ∈ items, (10 + 6 * ε) / 3 ≤ x)
  | quarterPlus (β : ℝ) (bound : β ≤ 6 - 6 * ε)
      (items : List ℝ) (sublist : List.Sublist items contents) (count : 4 ≤ items.length)
      (sizes : ∀ x ∈ items, (18 - 2 * ε - β) / 3 ≤ x)
  | largeMinus (items : List ℝ) (sublist : List.Sublist items contents) (count : 2 ≤ items.length)
      (sizes : ∀ x ∈ items, 6 + 2 * ε ≤ x)
  | largePlus (β : ℝ) (bound : β ≤ 6 - 6 * ε)
      (items : List ℝ) (sublist : List.Sublist items contents) (count : 2 ≤ items.length)
      (sizes : ∀ x ∈ items, (18 - 2 * ε - β) / 2 ≤ x)

theorem quota_sublist_load {contents items : List ℝ} (sublist : List.Sublist items contents)
    (nonneg : ∀ x ∈ contents, 0 ≤ x) (quota : ℕ) (lower : ℝ)
    (hl : 0 ≤ lower) (count : quota ≤ items.length) (sizes : ∀ x ∈ items, lower ≤ x) :
    (quota : ℝ) * lower ≤ contents.sum := by
  have hc : (quota : ℝ) ≤ (items.length : ℝ) := by exact_mod_cast count
  exact (mul_le_mul_of_nonneg_right hc hl).trans
    ((list_length_mul_le_sum items lower sizes).trans (sublist.sum_le_sum nonneg))

theorem OutsideCertificate.load {ε : ℝ} {contents : List ℝ}
    (h : OutsideCertificate ε contents) (hε : Admissible ε)
    (nonneg : ∀ x ∈ contents, 0 ≤ x) : 10 + 6 * ε ≤ contents.sum := by
  cases h with
  | top x member large => exact large.trans (List.single_le_sum nonneg x member)
  | easy items sublist count sizes =>
    have hs := quota_sublist_load sublist nonneg 2 (5 + 3 * ε) (by linarith [hε.1]) count sizes
    norm_num only [Nat.cast_ofNat] at hs
    linarith
  | quarterMinus items sublist count sizes =>
    have hs := quota_sublist_load sublist nonneg 3 ((10 + 6 * ε) / 3) (by linarith [hε.1]) count sizes
    norm_num only [Nat.cast_ofNat] at hs
    linarith
  | quarterPlus β bound items sublist count sizes =>
    have hs := quota_sublist_load sublist nonneg 4 ((18 - 2 * ε - β) / 3) (by linarith [hε.1]) count sizes
    norm_num only [Nat.cast_ofNat] at hs
    linarith [hε.2]
  | largeMinus items sublist count sizes =>
    have hs := quota_sublist_load sublist nonneg 2 (6 + 2 * ε) (by linarith [hε.1]) count sizes
    norm_num only [Nat.cast_ofNat] at hs
    linarith [hε.2]
  | largePlus β bound items sublist count sizes =>
    have hs := quota_sublist_load sublist nonneg 2 ((18 - 2 * ε - β) / 2) (by linarith [hε.1]) count sizes
    norm_num only [Nat.cast_ofNat] at hs
    linarith [hε.2]

theorem OutsideCertificate.mono {ε : ℝ} {contents more : List ℝ}
    (h : OutsideCertificate ε contents) (sublist : List.Sublist contents more) : OutsideCertificate ε more := by
  cases h with
  | top x member large => exact .top x (sublist.subset member) large
  | easy items hs count sizes => exact .easy items (hs.trans sublist) count sizes
  | quarterMinus items hs count sizes => exact .quarterMinus items (hs.trans sublist) count sizes
  | quarterPlus β bound items hs count sizes => exact .quarterPlus β bound items (hs.trans sublist) count sizes
  | largeMinus items hs count sizes => exact .largeMinus items (hs.trans sublist) count sizes
  | largePlus β bound items hs count sizes => exact .largePlus β bound items (hs.trans sublist) count sizes

end BinStretching
