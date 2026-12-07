module

public import BinStretching.FundedPromotions

/-! # Conserved remaining volume for the combined credit account -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open scoped BigOperators

noncomputable def State.remaining {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (s : State m ε ignored) (fundingIgnored : Fin m → ℝ) : ℝ :=
  (s.base.physical.packing.Φ +
    ∑ i, CombinedCredit.remainingIgnored fundingIgnored ⟨s.base.physical.packing, s.funding⟩ i) /
      (10 + 6 * ε)

theorem Run.budget {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (hi : ∀ i, 0 ≤ ignored i) (fundingIgnored : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ fundingIgnored i) (unit : ∀ i ∈ sources, 1 ≤ fundingIgnored i)
    (hΦ : 0 ≤ initialΦ) (hε : Admissible ε) (δ : ℝ)
    (budget : initialΦ + ∑ i, (ignored i + fundingIgnored i) ≤
      ((unused.card : ℝ) - 100 + δ) * (9 - ε)) :
    0 ≤ s.remaining fundingIgnored ∧
      s.remaining fundingIgnored ≤ (9 - ε) / (10 + 6 * ε) * ((unused.card : ℝ) - 100 + δ) -
        s.volume / (10 + 6 * ε) := by
  have run := h.components.2
  have hnonneg := (run.components.1.ledger hi).nonneg hΦ (Finset.sum_nonneg (fun i _ => hi i))
  have hr := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => run.remaining_nonneg hi fundingIgnored hf unit i)
  have hb := run.balance hi fundingIgnored
  have hden : 0 < 10 + 6 * ε := by linarith [hε.1]
  refine ⟨div_nonneg (add_nonneg hnonneg.1 hr) hden.le, ?_⟩
  unfold State.remaining State.volume
  calc
    _ ≤ (((unused.card : ℝ) - 100 + δ) * (9 - ε) -
        CombinedCredit.volume ⟨s.base.physical.packing, s.funding⟩) / (10 + 6 * ε) :=
      (div_le_div_iff_of_pos_right hden).mpr (by dsimp at hb; linarith)
    _ = _ := by ring

/-- Source releases and first-use releases share one conserved initial
budget. The complete promotion update therefore has enough real bins. -/
theorem Run.promotion_exists {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (subset : special ⊆ unused) (ordered : BinPool.Ordered (BinPool.initial unused special))
    (initialSize : (special.card : ℝ) =
      (⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉ : ℝ) + 20)
    (hi : ∀ i, 0 ≤ ignored i) (fundingIgnored : Fin m → ℝ)
    (hf : ∀ i, 0 ≤ fundingIgnored i) (unit : ∀ i ∈ sources, 1 ≤ fundingIgnored i)
    (hΦ : 0 ≤ initialΦ) (hε : Admissible ε) {δ : ℝ} (hδ : δ ≤ 4)
    (budget : initialΦ + ∑ i, (ignored i + fundingIgnored i) ≤
      ((unused.card : ℝ) - 100 + δ) * (9 - ε)) :
    ∃ pool, BinPool.PromotionBatch s.requested s.base.physical.pool pool ∧
      Run initial capacity ignored initialΦ ε unused special sources xs (s.promoted pool) ∧
      BinPool.Ordered pool ∧ ⌊(s.promoted pool).score⌋ ≤ (pool.promotions : ℤ) := by
  have hb := h.budget hi fundingIgnored hf unit hΦ hε δ budget
  obtain ⟨pool, batch⟩ := BinPool.PromotionBatch.exists s.base.physical.pool s.requested
    (h.promotion_available subset ordered hε hδ hb.1 initialSize hb.2)
  exact ⟨pool, batch, h.promote batch,
    batch.ordered (h.components.1.physical.components.2.1.invariants subset ordered).2.1,
    s.promoted_updated batch⟩

end BinStretching.RuleOne.Controller
