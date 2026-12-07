module

public import BinStretching.FundedHistory
public import BinStretching.PhysicalReserve

/-! # Actual ordered promotions with the combined credit account -/

@[expose] public section

namespace BinStretching

theorem BinPool.PromotionBatch.closedSpecial {m : ℕ} {n : ℕ} {s t : BinPool.State m}
    (h : BinPool.PromotionBatch n s t) : t.closedSpecial = s.closedSpecial := by
  induction h with
  | zero => rfl
  | next b hb first rest ih => exact ih

namespace RuleOne.Controller

noncomputable def State.promoted {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (s : State m ε ignored) (pool : BinPool.State m) : State m ε ignored :=
  ⟨⟨⟨s.base.physical.packing, pool⟩, s.base.table, s.score :: s.base.history⟩, s.funding, s.layout⟩

theorem Step.promote {m : ℕ} {initial capacity ignored : Fin m → ℝ} {ε : ℝ}
    (s : State m ε ignored) (pool : BinPool.State m)
    (batch : BinPool.PromotionBatch s.requested s.base.physical.pool pool) :
    Step initial capacity ignored ε s [] (s.promoted pool) := by
  refine ⟨Move.promote s.base pool batch, ?_, FundingMove.idle _,
    Allocation.stable (fun _ => Finset.Subset.refl _), (fun _ => Finset.Subset.refl _), ?_, rfl, rfl⟩
  · exact Evolution.administrative _
  · change pool.closedSpecial ∪ pool.closedOutside ⊆ _
    rw [batch.closedSpecial, batch.closedOutside]
    exact Finset.subset_union_left.trans Finset.subset_union_left

theorem Run.promote {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    {pool : BinPool.State m} (batch : BinPool.PromotionBatch s.requested s.base.physical.pool pool) :
    Run initial capacity ignored initialΦ ε unused special sources xs (s.promoted pool) :=
  Run.next h (Step.promote s pool batch)

theorem CertifiedRun.promote {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    {pool : BinPool.State m} (batch : BinPool.PromotionBatch s.requested s.base.physical.pool pool) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources xs (s.promoted pool) := by
  apply CertifiedRun.next h (Step.promote s pool batch)
  intro i hi
  change i ∈ pool.closedOutside \ s.base.physical.pool.closedOutside at hi
  rw [batch.closedOutside] at hi
  simp at hi

theorem State.promoted_updated {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (s : State m ε ignored) {pool : BinPool.State m}
    (batch : BinPool.PromotionBatch s.requested s.base.physical.pool pool) :
    ⌊(s.promoted pool).score⌋ ≤ (pool.promotions : ℤ) := by
  have he : (s.promoted pool).score = s.score := by
    unfold State.score State.promoted PhysicalPool.score promotionView
    dsimp
    rw [batch.summary.2.2.2.1]
  have hu := PhysicalPool.requestedPromotions_update ε
    (promotionView (s.funding.spent.card : ℝ) s.base.physical)
  change (s.base.physical.pool.promotions : ℤ) + (s.requested : ℤ) =
    max (s.base.physical.pool.promotions : ℤ) ⌊s.score⌋ at hu
  rw [he, batch.summary.2.2.2.2.1, Nat.cast_add, hu]
  exact le_max_right _ _

/-- The physical candidate bound is valid for the actual combined score.
Only the score changes; the tracked half-full set and pool remain physical. -/
theorem Run.promotion_available {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (subset : special ⊆ unused) (ordered : BinPool.Ordered (BinPool.initial unused special))
    {δ remaining : ℝ} (hε : Admissible ε) (hδ : δ ≤ 4) (hp : 0 ≤ remaining)
    (initialSize : (special.card : ℝ) =
      (⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉ : ℝ) + 20)
    (budget : remaining ≤ (9 - ε) / (10 + 6 * ε) * ((unused.card : ℝ) - 100 + δ) -
      s.volume / (10 + 6 * ε)) :
    s.requested ≤ (BinPool.candidates s.base.physical.pool).card := by
  by_cases hn : s.requested = 0
  · rw [hn]
    exact Nat.zero_le _
  have hpos : 0 < s.requested := Nat.pos_of_ne_zero hn
  have inv := h.components.1
  have hi := inv.physical.components.2.1.invariants subset ordered
  have hc : (unused.card : ℝ) = (s.base.physical.pool.unused.card : ℝ) +
      (s.base.physical.pool.removedSpecial : ℝ) + (s.base.physical.pool.removedOutside : ℝ) := by
    exact_mod_cast hi.2.2.1.symm
  have hd : (s.base.physical.pool.special.card : ℝ) + (s.base.physical.pool.removedSpecial : ℝ) =
      (special.card : ℝ) + (s.base.physical.pool.promotions : ℝ) := by exact_mod_cast hi.2.2.2
  have hf : (s.base.physical.pool.promotions : ℝ) + (s.requested : ℝ) =
      (⌊s.score⌋ : ℝ) := by
    exact_mod_cast PhysicalPool.requestedPromotions_positive ε
      (promotionView (s.funding.spent.card : ℝ) s.base.physical) hpos
  have reserve := fillUp_promotion_reserve ((9 - ε) / (10 + 6 * ε))
    unused.card s.base.physical.pool.unused.card s.base.physical.pool.removedSpecial
    s.base.physical.pool.removedOutside δ (s.volume / (10 + 6 * ε)) remaining
    (fillUp_ratio_bounds hε).1 hδ hc hp budget
  have hnreal : (s.base.physical.pool.special.card : ℝ) + (s.requested : ℝ) + 63 <
      (s.base.physical.pool.unused.card : ℝ) := by
    change (s.base.physical.pool.promotions : ℝ) + (s.requested : ℝ) =
      (⌊s.volume / (10 + 6 * ε) - (s.base.physical.pool.removedOutside : ℝ)⌋ : ℝ) at hf
    linarith
  have hncard : s.base.physical.pool.special.card + s.requested + 63 < s.base.physical.pool.unused.card := by
    exact_mod_cast hnreal
  have h₁ := Finset.card_le_card_sdiff_add_card (s := s.base.physical.pool.unused) (t := s.base.physical.pool.special)
  have h₂ := Finset.card_le_card_sdiff_add_card (s := s.base.physical.pool.unused \ s.base.physical.pool.special)
    (t := PhysicalPool.halfFull s.base.physical)
  have hh := inv.tracked.half_full_bound inv.table
  rw [PhysicalPool.candidates_eq_exclude_half]
  omega

end RuleOne.Controller
end BinStretching
