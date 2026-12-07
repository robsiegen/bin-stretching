module

public import BinStretching.FillUpSpecialFamilyCoverage
public import BinStretching.FillUpImmediateTopHistory
public import BinStretching.FillUpPairTopCounts
public import BinStretching.FillUpSeparatedGroups

/-! # Top-weight payment for all touched target bins beyond an outside witness -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def topChargeError : Family → ℕ
  | .inl .easy => 2
  | .inr (.inl .quarterPlus) => 1
  | _ => 0

theorem topChargeError_sum : (∑ k, topChargeError k) = 3 := by
  simp [Fintype.sum_sum_type, sum_ffKinds, sum_hardKinds, topChargeError]

theorem Result.target_family_top_weight {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (target : Finset (Fin m)) (beyond : ∀ b ∈ target, barrier < b) (kind : Family) :
    4 * (target ∩ result.final.prepared.state.layout.owned kind).card ≤
      result.final.prepared.state.layout.methods.itemWeight (topWeight ε) kind + topChargeError kind := by
  let s := result.final.prepared.state
  have hε := result.assumptions.admissible
  have subset (k : Family) : target ∩ s.layout.owned k ⊆ (s.layout.owned k).filter (barrier < ·) := by
    intro b member
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp member).2, beyond b (Finset.mem_inter.mp member).1⟩
  rcases kind with k | (k | k)
  · cases k
    case easy =>
      have count : (target ∩ s.layout.owned (.inl .easy)).card ≤ (s.layout.methods.ff .easy).state.opened := by
        have bound := Finset.card_le_card (Finset.inter_subset_right (s₁ := target) (s₂ := s.layout.owned (.inl .easy)))
        simpa [Layout.owned, FFBinding.owned] using bound
      have weight := (s.layout.methods.ff .easy).easy_opened_top_weight hε
      change 4 * (target ∩ s.layout.owned (.inl .easy)).card ≤ (s.layout.methods.ff .easy).itemWeight (topWeight ε) + 2
      omega
    case quarterMinus =>
      have count := (Finset.card_le_card (subset (.inl .quarterMinus))).trans (result.quarter_beyond_count barrier witness)
      have weight := (s.layout.methods.ff .quarterMinus).quarterMinus_opened_top_weight hε
      change 4 * (target ∩ s.layout.owned (.inl .quarterMinus)).card ≤ (s.layout.methods.ff .quarterMinus).itemWeight (topWeight ε) + 0
      dsimp only [s] at count weight ⊢
      omega
    all_goals
      rw [result.special_family_target_empty barrier witness target beyond _ (by trivial)]
      simp
  · have count := (Finset.card_le_card (subset (.inr (.inl k)))).trans
      (result.final.prepared.run.toMethodRun.hard_beyond hε result.assumptions.subset result.assumptions.ordered barrier witness k)
    by_cases quarter : k = .quarterPlus
    · subst k
      have weight := (s.layout.methods.hard .quarterPlus).quarterPlus_opened_top_weight hε
      change 4 * (target ∩ s.layout.owned (.inr (.inl .quarterPlus))).card ≤ ((s.layout.methods.hard .quarterPlus).items.map (topWeight ε)).sum + 1
      dsimp only [s] at count weight ⊢
      omega
    · have weight := (s.layout.methods.hard k).large_opened_top_weight hε quarter
      have error : topChargeError (.inr (.inl k)) = 0 := by cases k <;> simp_all [topChargeError]
      rw [error, Nat.add_zero]
      exact (Nat.mul_le_mul_left 4 count).trans weight
  · cases k
    have count := Finset.card_le_card (subset (.inr (.inr ())))
    have weight := result.immediate_top_beyond barrier witness
    exact (Nat.mul_le_mul_left 4 count).trans weight

theorem Result.target_top_weight {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (target : Finset (Fin m)) (beyond : ∀ b ∈ target, barrier < b)
    (origin : target ⊆ unused) (touched : target ⊆ result.final.prepared.state.base.physical.pool.touched) :
    4 * target.card ≤ (result.consumed.map (topWeight ε)).sum + 3 := by
  have coverage := result.final.prepared.run.toMethodRun.coverage_bound result.assumptions.admissible target origin touched
  have paid := Finset.sum_le_sum (s := Finset.univ) (fun k _ => result.target_family_top_weight barrier witness target beyond k)
  have weight := result.final.prepared.run.toMethodRun.item_weight_budget result.assumptions.admissible (topWeight ε)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, topChargeError_sum] at paid
  exact (Nat.mul_le_mul_left 4 coverage).trans (paid.trans (Nat.add_le_add_right weight 3))

end BinStretching.FillUpPolicy
