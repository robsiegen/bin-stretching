module

public import BinStretching.FundedBudget

/-!
# Reserve guarantees derived from Rules 1 and 2

The certified controller proves both rules for its combined credit.
Consequently the reserve theorem and the existence of a complete ordered
promotion update require no assumed average-volume inequality.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open scoped BigOperators

theorem CertifiedRun.reserves {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (subset : special ⊆ unused) (ordered : BinPool.Ordered (BinPool.initial unused special))
    (initialSize : (special.card : ℝ) =
      (⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉ : ℝ) + 20)
    (hi : ∀ i, 0 ≤ ignored i) (fundingIgnored : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ fundingIgnored i) (unit : ∀ i ∈ sources, 1 ≤ fundingIgnored i)
    (hΦ : 0 ≤ initialΦ) (hε : Admissible ε) {δ : ℝ} (hδ : δ ≤ 4)
    (budget : initialΦ + ∑ i, (ignored i + fundingIgnored i) ≤
      ((unused.card : ℝ) - 100 + δ) * (9 - ε))
    (updated : ⌊s.score⌋ ≤ (s.base.physical.pool.promotions : ℤ)) :
    15 < s.base.physical.pool.special.card ∧
      s.base.physical.pool.special.card + 57 < s.base.physical.pool.unused.card ∧
      8 ≤ (s.base.physical.pool.special \ s.base.physical.pool.touched).card ∧
      50 ≤ (BinPool.candidates s.base.physical.pool).card ∧
      s.remaining fundingIgnored < (s.base.physical.pool.unused.card : ℝ) -
        (s.base.physical.pool.special.card : ℝ) - 57 ∧
      s.remaining fundingIgnored ≤ (9 - ε) / (10 + 6 * ε) *
        ((s.base.physical.pool.unused.card : ℝ) - 92) := by
  have inv := h.invariants.1.components.1
  have poolInv := inv.physical.components.2.1.invariants subset ordered
  have hb := h.invariants.1.budget hi fundingIgnored hf unit hΦ hε δ budget
  have rules := h.rules hi hε
  have ht : 0 < 10 + 6 * ε := by linarith [hε.1]
  have hc : (unused.card : ℝ) = (s.base.physical.pool.unused.card : ℝ) +
      (s.base.physical.pool.removedSpecial : ℝ) + (s.base.physical.pool.removedOutside : ℝ) := by
    exact_mod_cast poolInv.2.2.1.symm
  have hdcount : (s.base.physical.pool.special.card : ℝ) + (s.base.physical.pool.removedSpecial : ℝ) =
      (special.card : ℝ) + (s.base.physical.pool.promotions : ℝ) := by exact_mod_cast poolInv.2.2.2
  have hd : (s.base.physical.pool.special.card : ℝ) =
      (⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉ : ℝ) + 20 -
        (s.base.physical.pool.removedSpecial : ℝ) + (s.base.physical.pool.promotions : ℝ) := by linarith
  have h1 : (9 - ε) / (10 + 6 * ε) * ((s.base.physical.pool.removedSpecial : ℝ) +
      (s.base.physical.pool.removedOutside : ℝ) - 4) ≤ s.volume / (10 + 6 * ε) := by
    simpa only [div_mul_eq_mul_div] using (div_le_div_iff_of_pos_right ht).mpr rules.1
  have h2 : (s.base.physical.pool.removedOutside : ℝ) + (s.base.physical.pool.promotions : ℝ) - 6 ≤
      s.volume / (10 + 6 * ε) := (le_div_iff₀ ht).mpr (by nlinarith [rules.2.1])
  have h3 : (⌊s.volume / (10 + 6 * ε) - (s.base.physical.pool.removedOutside : ℝ)⌋ : ℝ) ≤
      (s.base.physical.pool.promotions : ℝ) := by exact_mod_cast updated
  have reserve := fillUp_reserves ((9 - ε) / (10 + 6 * ε)) unused.card s.base.physical.pool.unused.card
    s.base.physical.pool.removedSpecial s.base.physical.pool.removedOutside s.base.physical.pool.promotions
    s.base.physical.pool.special.card δ (s.volume / (10 + 6 * ε)) (s.remaining fundingIgnored)
    (fillUp_ratio_bounds hε) (Nat.cast_nonneg _) hδ hc hd hb.1 hb.2 h1 h2 h3
  have hdNat : 15 < s.base.physical.pool.special.card := by exact_mod_cast reserve.1
  have huNat : s.base.physical.pool.special.card + 57 < s.base.physical.pool.unused.card := by
    have he : (s.base.physical.pool.special.card : ℝ) + 57 < (s.base.physical.pool.unused.card : ℝ) :=
      by linarith [reserve.2.1]
    exact_mod_cast he
  have he : s.base.physical.pool.special \ PhysicalPool.halfFull s.base.physical =
      s.base.physical.pool.special \ s.base.physical.pool.touched := by
    ext i
    simp only [PhysicalPool.halfFull, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · intro hi
      exact ⟨hi.1, fun ht => hi.2 ⟨poolInv.1 hi.1, ht⟩⟩
    · intro hi
      exact ⟨hi.1, fun ht => hi.2 ht.2⟩
  have hin := fillUp_untouched_inside s.base.physical.pool.special (PhysicalPool.halfFull s.base.physical)
    hdNat rules.2.2
  rw [he] at hin
  have hout := fillUp_untouched_outside s.base.physical.pool.unused s.base.physical.pool.special
    (PhysicalPool.halfFull s.base.physical) huNat rules.2.2
  rw [← PhysicalPool.candidates_eq_exclude_half] at hout
  exact ⟨hdNat, huNat, hin, hout, reserve.2.2.1, reserve.2.2.2⟩

/-- Rule 3 can execute its entire batch and leaves the reserves required
by the packing methods. Rule 1 is proved by the controller execution. -/
theorem CertifiedRun.update_exists {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (subset : special ⊆ unused) (ordered : BinPool.Ordered (BinPool.initial unused special))
    (initialSize : (special.card : ℝ) =
      (⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉ : ℝ) + 20)
    (hi : ∀ i, 0 ≤ ignored i) (fundingIgnored : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ fundingIgnored i) (unit : ∀ i ∈ sources, 1 ≤ fundingIgnored i)
    (hΦ : 0 ≤ initialΦ) (hε : Admissible ε) {δ : ℝ} (hδ : δ ≤ 4)
    (budget : initialΦ + ∑ i, (ignored i + fundingIgnored i) ≤
      ((unused.card : ℝ) - 100 + δ) * (9 - ε)) :
    ∃ pool, BinPool.PromotionBatch s.requested s.base.physical.pool pool ∧
      CertifiedRun initial capacity ignored initialΦ ε unused special sources xs (s.promoted pool) ∧
      BinPool.Ordered pool ∧ 15 < pool.special.card ∧ pool.special.card + 57 < pool.unused.card ∧
      8 ≤ (pool.special \ pool.touched).card ∧ 50 ≤ (BinPool.candidates pool).card := by
  obtain ⟨pool, batch, _, ho, updated⟩ := h.invariants.1.promotion_exists subset ordered initialSize
    hi fundingIgnored hf unit hΦ hε hδ budget
  have next := h.promote batch
  have reserve := next.reserves subset ordered initialSize hi fundingIgnored hf unit hΦ hε hδ budget updated
  exact ⟨pool, batch, next, ho, reserve.1, reserve.2.1, reserve.2.2.1, reserve.2.2.2.1⟩

end BinStretching.RuleOne.Controller
