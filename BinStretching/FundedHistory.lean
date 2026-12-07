module

public import BinStretching.RuleOneController
public import BinStretching.CertifiedExecution

/-!
# Rule 2 for the same combined credit used by Rule 1

The promotion history includes source releases. Funding may occur in
the same controller step as a placement or update. Its spent-source set
is monotone, so it cannot increase the six-unit loss over an interval.
Every history value is bounded by an actual earlier physical score with
already assigned funding; no hypothetical maximizer is assumed.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open scoped BigOperators

noncomputable def State.volume {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : ℝ :=
  CombinedCredit.volume ⟨s.base.physical.packing, s.funding⟩

noncomputable def State.score {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : ℝ :=
  PhysicalPool.score ε (promotionView (s.funding.spent.card : ℝ) s.base.physical)

noncomputable def State.requested {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : ℕ :=
  PhysicalPool.requestedPromotions ε (promotionView (s.funding.spent.card : ℝ) s.base.physical)

theorem FundingMove.spent_mono {m : ℕ} {s t : StageOneFunding.State m} (h : FundingMove s t) :
    s.spent ⊆ t.spent := by
  cases h with
  | idle => exact Finset.Subset.refl _
  | spend step => exact step.spent_mono

theorem Move.forcedOutside_mono {m : ℕ} {initial capacity : Fin m → ℝ} {ε extra : ℝ}
    {s t : FillUpExecution.State m} {items : List ℝ} (h : Move initial capacity ε extra s items t) :
    s.table.forcedOutside ⊆ t.table.forcedOutside := by
  cases h with
  | idle => exact Finset.Subset.refl _
  | execute step => exact step.forcedOutside_mono
  | promote => exact Finset.Subset.refl _

theorem Move.history_cases {m : ℕ} {initial capacity : Fin m → ℝ} {ε extra : ℝ}
    {s t : FillUpExecution.State m} {items : List ℝ} (h : Move initial capacity ε extra s items t)
    (hε : Admissible ε) (he : 0 ≤ extra) {v : ℝ} (hv : v ∈ t.history) :
    v ∈ s.history ∨ v ≤ PhysicalPool.score ε (promotionView extra s.physical) := by
  cases h with
  | idle => exact Or.inl hv
  | promote pool batch =>
    rcases List.mem_cons.mp hv with rfl | old
    · exact Or.inr le_rfl
    · exact Or.inl old
  | execute step =>
    rcases step.history_cases hv with old | new
    · exact Or.inl old
    · right
      rw [new]
      unfold PhysicalPool.score promotionView
      have hden : 0 < 10 + 6 * ε := by linarith [hε.1]
      exact sub_le_sub_right ((div_le_div_iff_of_pos_right hden).mpr (by dsimp; linarith)) _

theorem Run.from_initial {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s) :
    PhysicalPool.Steps initial capacity (PhysicalPool.initial unused special ignored initialΦ) s.base.physical := by
  induction h with
  | initial => exact PhysicalPool.Steps.refl _
  | next previous step ih => exact ih.trans step.physical.physical_steps

theorem Run.history_sound {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε) :
    ∀ v ∈ s.base.history, ∃ earlier table ys extra,
      PhysicalPool.Run initial capacity ignored initialΦ unused special ys earlier ∧
      PhysicalPool.Tracks table earlier ∧ FillUpStages.Reachable table ∧
      PhysicalPool.Steps initial capacity earlier s.base.physical ∧
      extra ≤ (s.funding.spent.card : ℝ) ∧ v ≤ PhysicalPool.score ε (promotionView extra earlier) := by
  induction h with
  | initial => intro v hv; cases hv
  | @next xs items before after previous step ih =>
    intro v hv
    rcases step.physical.history_cases hε (Nat.cast_nonneg _) hv with old | new
    · obtain ⟨earlier, table, ys, extra, hr, ht, htr, hs, he, hv⟩ := ih v old
      have hm : (before.funding.spent.card : ℝ) ≤ (after.funding.spent.card : ℝ) := by
        exact_mod_cast Finset.card_le_card step.funding.spent_mono
      exact ⟨earlier, table, ys, extra, hr, ht, htr, hs.trans step.physical.physical_steps, he.trans hm, hv⟩
    · exact ⟨before.base.physical, before.base.table, xs, (after.funding.spent.card : ℝ),
        previous.components.1.physical, previous.components.1.tracked, previous.components.1.table,
        step.physical.physical_steps, le_rfl, new⟩

theorem Run.rule_two {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (hi : ∀ i, 0 ≤ ignored i) (hε : Admissible ε)
    (completed : ∀ i ∈ s.base.physical.pool.closedOutside, i ∉ s.base.table.forcedOutside →
      10 + 6 * ε ≤ (s.base.physical.packing.bins i).sum) :
    (10 + 6 * ε) * ((s.base.physical.pool.removedOutside : ℝ) +
      (s.base.physical.pool.promotions : ℝ) - 6) ≤ s.volume := by
  have inv := h.components.1
  have hinit := (PhysicalPool.Tracks.initial unused special ignored initialΦ).outside_score_drop_with_extra
    FillUpStages.Reachable.initial inv.table
    (PhysicalPool.Run.initial (initial := initial) (capacity := capacity))
    h.from_initial hi hε (fun i hir hn => completed i (Finset.mem_sdiff.mp hir).1 hn)
    0 (s.funding.spent.card : ℝ) (Nat.cast_nonneg _)
  have hz : -6 ≤ s.volume / (10 + 6 * ε) - (s.base.physical.pool.removedOutside : ℝ) := by
    simpa [PhysicalPool.initial, BinPool.initial, State.volume, CombinedCredit.volume] using hinit
  have hd : ∀ v ∈ s.base.history,
      v - 6 ≤ s.volume / (10 + 6 * ε) - (s.base.physical.pool.removedOutside : ℝ) := by
    intro v hv
    obtain ⟨earlier, table, ys, extra, hr, ht, htr, hs, he, hv⟩ := h.history_sound hε v hv
    have drop := ht.outside_score_drop_with_extra htr inv.table hr hs hi hε
      (fun i hir hn => completed i (Finset.mem_sdiff.mp hir).1 hn) extra (s.funding.spent.card : ℝ) he
    change v ≤ (earlier.packing.V + extra) / (10 + 6 * ε) - (earlier.pool.removedOutside : ℝ) at hv
    change v - 6 ≤ (s.base.physical.packing.V + (s.funding.spent.card : ℝ)) /
      (10 + 6 * ε) - (s.base.physical.pool.removedOutside : ℝ)
    linarith
  have hp : (s.base.physical.pool.promotions : ℝ) = (promotionCount s.base.history : ℝ) := by
    exact_mod_cast inv.counter
  rw [hp]
  exact fillUp_rule_two_from_history hε s.base.history s.volume s.base.physical.pool.removedOutside hz hd

theorem Step.certified {m : ℕ} {initial capacity ignored : Fin m → ℝ} {ε : ℝ}
    {s t : State m ε ignored} {items : List ℝ} (h : Step initial capacity ignored ε s items t)
    (before : FillUpExecution.Certified ε s.base)
    (newly : ∀ i ∈ t.base.physical.pool.closedOutside \ s.base.physical.pool.closedOutside,
      i ∉ t.base.table.forcedOutside → OutsideCertificate ε (t.base.physical.packing.bins i)) :
    FillUpExecution.Certified ε t.base := by
  intro i hi hn
  by_cases hold : i ∈ s.base.physical.pool.closedOutside
  · exact (before i hold (fun hf => hn (h.physical.forcedOutside_mono hf))).mono
      (h.physical.physical_steps.packing_steps.contents_sublist i)
  · exact newly i (Finset.mem_sdiff.mpr ⟨hi, hold⟩) hn

inductive CertifiedRun {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε : ℝ)
    (unused special sources : Finset (Fin m)) : List ℝ → State m ε ignored → Prop
  | initial (layout : Layout ε ignored (FillUpExecution.initial unused special ignored initialΦ).physical.packing)
      (empty : ∀ k, layout.owned k = ∅) :
      CertifiedRun initial capacity ignored initialΦ ε unused special sources []
        ⟨FillUpExecution.initial unused special ignored initialΦ, StageOneFunding.initial sources, layout⟩
  | next {xs items s t}
      (previous : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
      (step : Step initial capacity ignored ε s items t)
      (newly : ∀ i ∈ t.base.physical.pool.closedOutside \ s.base.physical.pool.closedOutside,
        i ∉ t.base.table.forcedOutside → OutsideCertificate ε (t.base.physical.packing.bins i)) :
      CertifiedRun initial capacity ignored initialΦ ε unused special sources (items ++ xs) t

theorem CertifiedRun.invariants {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s) :
    Run initial capacity ignored initialΦ ε unused special sources xs s ∧ FillUpExecution.Certified ε s.base := by
  induction h with
  | initial layout empty =>
    exact ⟨Run.initial layout empty, by
      simp [FillUpExecution.Certified, FillUpExecution.initial, PhysicalPool.initial, BinPool.initial]⟩
  | next previous step newly ih => exact ⟨Run.next ih.1 step, step.certified ih.2 newly⟩

theorem CertifiedRun.rules {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (hi : ∀ i, 0 ≤ ignored i) (hε : Admissible ε) :
    (9 - ε) * ((s.base.physical.pool.removedSpecial : ℝ) + (s.base.physical.pool.removedOutside : ℝ) - 4) ≤ s.volume ∧
    (10 + 6 * ε) * ((s.base.physical.pool.removedOutside : ℝ) + (s.base.physical.pool.promotions : ℝ) - 6) ≤ s.volume ∧
    (PhysicalPool.halfFull s.base.physical).card ≤ 8 := by
  have h1 := h.invariants.1.rule_one hε hi
  refine ⟨h1.1, ?_, h1.2⟩
  apply h.invariants.1.rule_two hi hε
  intro i hir hn
  exact (h.invariants.2 i hir hn).load hε (h.invariants.1.components.1.physical.components.1.bin_nonneg i)

end BinStretching.RuleOne.Controller
