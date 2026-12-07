module

public import BinStretching.QuotaGroups

/-!
# Hard-item guarantees at every prefix

These instantiate the item-by-item group execution with Table
`tbl:heavylarge`: quarter-plus uses quotas 2 and 4 and ratio 4;
both large types use quotas 1 and 2, with their respective ratios.
The quarter-plus hypothesis on β is precisely the branch in which
that item range can be nonempty.
-/

@[expose] public section

namespace BinStretching

open GroupSchedule QuotaGroups

def quarterPlusQuota : Phase → ℕ
  | .special => 2
  | .outside => 4

def largeQuota : Phase → ℕ
  | .special => 1
  | .outside => 2



theorem quarterPlus_prefix_volume {ε β : ℝ} (hε : Admissible ε)
    (hβlo : (9 - ε) / 2 ≤ β) (hβhi : β ≤ 6 - 6 * ε)
    {xs : List ℝ} {s : QuotaGroups.State}
    (h : Run 4 quarterPlusQuota ((18 - 2 * ε - β) / 3) xs s) :
    (9 - ε) * ((s.schedule.special : ℝ) + (s.schedule.outside : ℝ)) ≤ xs.sum := by
  apply h.prefix_volume (by norm_num)
  · norm_num only [quarterPlusQuota, Nat.cast_ofNat]
    linarith
  · norm_num only [quarterPlusQuota, Nat.cast_ofNat]
    linarith [hε.1]
  · norm_num only [quarterPlusQuota, Nat.cast_ofNat]
    linarith [hε.1]

theorem largeMinus_prefix_volume {ε : ℝ} (hε : Admissible ε)
    {xs : List ℝ} {s : QuotaGroups.State}
    (h : Run 1 largeQuota (6 + 2 * ε) xs s) :
    (9 - ε) * ((s.schedule.special : ℝ) + (s.schedule.outside : ℝ)) ≤ xs.sum := by
  apply h.prefix_volume (by norm_num)
  · norm_num only [largeQuota, Nat.cast_one, Nat.cast_ofNat]
    linarith [hε.2]
  · norm_num only [largeQuota, Nat.cast_one, Nat.cast_ofNat]
    linarith [hε.1]
  · norm_num only [largeQuota, Nat.cast_one, Nat.cast_ofNat]
    linarith [hε.1]

/-- The actual large-plus ratio stays between one and three throughout
all allowed stages. -/
theorem largePlus_ratio_bounds {ε β : ℝ} (hε : Admissible ε)
    (hβlo : 4 - 4 * ε ≤ β) (hβhi : β ≤ 6 - 6 * ε) :
    1 ≤ (18 - 2 * ε) / β - 2 ∧ (18 - 2 * ε) / β - 2 < 3 := by
  have hβ : 0 < β := by linarith [hε.2]
  constructor
  · have hd : 3 ≤ (18 - 2 * ε) / β := (le_div_iff₀ hβ).mpr (by linarith [hε.1])
    linarith
  · have hd : (18 - 2 * ε) / β < 5 := (div_lt_iff₀ hβ).mpr (by linarith [hε.2])
    linarith

theorem largePlus_prefix_volume {ε β : ℝ} (hε : Admissible ε)
    (hβlo : 4 - 4 * ε ≤ β) (hβhi : β ≤ 6 - 6 * ε)
    {xs : List ℝ} {s : QuotaGroups.State}
    (h : Run ((18 - 2 * ε) / β - 2) largeQuota ((18 - 2 * ε - β) / 2) xs s) :
    (9 - ε) * ((s.schedule.special : ℝ) + (s.schedule.outside : ℝ)) ≤ xs.sum := by
  have hβ : 0 < β := by linarith [hε.2]
  apply h.prefix_volume (largePlus_ratio_bounds hε hβlo hβhi).1
  · norm_num only [largeQuota, Nat.cast_one, Nat.cast_ofNat]
    linarith
  · norm_num only [largeQuota, Nat.cast_one, Nat.cast_ofNat]
    have he := div_mul_cancel₀ (18 - 2 * ε) hβ.ne'
    nlinarith
  · norm_num only [largeQuota, Nat.cast_one, Nat.cast_ofNat]
    linarith [hε.1]





end BinStretching
