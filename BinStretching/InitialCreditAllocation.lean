module

public import BinStretching.FundedReserves
public import BinStretching.PhysicalThreats
public import BinStretching.RuleOneInitialization

/-!
# Initial physical ignored volume is partitioned once

Initial quarter-pair bins release their ignored volume on first use.
Source bins are disjoint from that set and supply one Stage-1 unit each.
All other ignored volume remains in the source-side residual account.
The two accounts sum exactly to the real initial ignored volume.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open scoped BigOperators

structure InitialCredit (m : ℕ) where
  ignored : Fin m → ℝ
  firstUse : Finset (Fin m)
  sources : Finset (Fin m)
  nonneg : ∀ i, 0 ≤ ignored i
  separate : Disjoint firstUse sources
  unit : ∀ i ∈ sources, 1 ≤ ignored i

noncomputable def InitialCredit.first {m : ℕ} (a : InitialCredit m) (i : Fin m) : ℝ :=
  if i ∈ a.firstUse then a.ignored i else 0

noncomputable def InitialCredit.source {m : ℕ} (a : InitialCredit m) (i : Fin m) : ℝ :=
  if i ∈ a.firstUse then 0 else a.ignored i

theorem InitialCredit.first_nonneg {m : ℕ} (a : InitialCredit m) (i : Fin m) : 0 ≤ a.first i := by
  unfold first
  split_ifs
  · exact a.nonneg i
  · rfl

theorem InitialCredit.source_nonneg {m : ℕ} (a : InitialCredit m) (i : Fin m) : 0 ≤ a.source i := by
  unfold source
  split_ifs
  · rfl
  · exact a.nonneg i

@[simp] theorem InitialCredit.partition {m : ℕ} (a : InitialCredit m) (i : Fin m) :
    a.first i + a.source i = a.ignored i := by
  by_cases hi : i ∈ a.firstUse <;> simp [first, source, hi]

theorem InitialCredit.source_unit {m : ℕ} (a : InitialCredit m) (i : Fin m) (hi : i ∈ a.sources) :
    1 ≤ a.source i := by
  have hn : i ∉ a.firstUse := fun hm => Finset.disjoint_left.mp a.separate hm hi
  simpa [source, hn] using a.unit i hi

theorem CertifiedRun.accounted_rules {m : ℕ} {initial capacity : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special : Finset (Fin m)} {xs : List ℝ} (credit : InitialCredit m) {s : State m ε credit.first}
    (h : CertifiedRun initial capacity credit.first initialΦ ε unused special credit.sources xs s)
    (hε : Admissible ε) :
    (9 - ε) * ((s.base.physical.pool.removedSpecial : ℝ) + (s.base.physical.pool.removedOutside : ℝ) - 4) ≤ s.volume ∧
    (10 + 6 * ε) * ((s.base.physical.pool.removedOutside : ℝ) + (s.base.physical.pool.promotions : ℝ) - 6) ≤ s.volume ∧
    (PhysicalPool.halfFull s.base.physical).card ≤ 8 ∧ s.volume ≤ xs.sum + ∑ i, credit.ignored i := by
  have rules := h.rules credit.first_nonneg hε
  exact ⟨rules.1, rules.2.1, rules.2.2,
    h.invariants.1.components.2.no_double_credit credit.first_nonneg credit.source credit.ignored
      credit.source_nonneg credit.source_unit (fun i => (credit.partition i).le)⟩

theorem CertifiedRun.accounted_update {m : ℕ} {initial capacity : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special : Finset (Fin m)} {xs : List ℝ} (credit : InitialCredit m) {s : State m ε credit.first}
    (h : CertifiedRun initial capacity credit.first initialΦ ε unused special credit.sources xs s)
    (subset : special ⊆ unused) (ordered : BinPool.Ordered (BinPool.initial unused special))
    (initialSize : (special.card : ℝ) =
      (⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉ : ℝ) + 20)
    (hΦ : 0 ≤ initialΦ) (hε : Admissible ε) {δ : ℝ} (hδ : δ ≤ 4)
    (budget : initialΦ + ∑ i, credit.ignored i ≤ ((unused.card : ℝ) - 100 + δ) * (9 - ε)) :
    ∃ pool, BinPool.PromotionBatch s.requested s.base.physical.pool pool ∧
      CertifiedRun initial capacity credit.first initialΦ ε unused special credit.sources xs (s.promoted pool) ∧
      BinPool.Ordered pool ∧ 15 < pool.special.card ∧ pool.special.card + 57 < pool.unused.card ∧
      8 ≤ (pool.special \ pool.touched).card ∧ 50 ≤ (BinPool.candidates pool).card := by
  exact h.update_exists subset ordered initialSize credit.first_nonneg credit.source credit.source_nonneg
    credit.source_unit hΦ hε hδ (by simpa only [credit.partition] using budget)

end BinStretching.RuleOne.Controller
