module

public import BinStretching.FillUpHardLowOwnership
public import BinStretching.FillUpJointPotential

/-! # Low targets can use only large-minus and quarter-minus outside groups -/

@[expose] public section

namespace BinStretching.RuleOne

open scoped BigOperators

theorem sum_hardKinds {α : Type*} [AddCommMonoid α] (f : HardKind → α) :
    (∑ k, f k) = f .quarterPlus + f .largeMinus + f .largePlusBefore + f .largePlusAfter := by
  change Finset.sum {.quarterPlus, .largeMinus, .largePlusBefore, .largePlusAfter} f = _
  simp [add_assoc]

theorem sum_ffKinds {α : Type*} [AddCommMonoid α] (f : FFKind → α) :
    (∑ k, f k) = f .firstSmall + f .secondSmall + f .easy + f .quarter + f .large + f .quarterMinus := by
  change Finset.sum {.firstSmall, .secondSmall, .easy, .quarter, .large, .quarterMinus} f = _
  simp [add_assoc]

end BinStretching.RuleOne

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
open scoped BigOperators

theorem Result.nonminus_low_inter {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (target : Finset (Fin m)) (beyond : ∀ b ∈ target, barrier < b) (separate : Disjoint target classes.empty)
    (kind : HardKind) (notMinus : kind ≠ .largeMinus) :
    target ∩ result.final.prepared.state.layout.hardOwned kind = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b member
  obtain ⟨selected, owned⟩ := Finset.mem_inter.mp member
  have empty := result.hard_low_ownership barrier witness kind notMinus b owned (beyond b selected)
  exact Finset.disjoint_left.mp separate selected empty

theorem Result.low_group_count {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty)
    (target : Finset (Fin m)) (beyond : ∀ b ∈ target, barrier < b) (separate : Disjoint target classes.empty)
    (origin : target ⊆ unused) (touched : target ⊆ result.final.prepared.state.base.physical.pool.touched) :
    target.card ≤ (result.final.prepared.state.layout.methods.ff .quarterMinus).state.opened / 4 +
      (result.final.prepared.state.layout.methods.hard .largeMinus).state.schedule.outside + 1 := by
  have coverage := result.grouped_beyond_coverage barrier witness notPair nonempty target beyond origin touched
  rw [sum_hardKinds,
    result.nonminus_low_inter barrier witness target beyond separate .quarterPlus (by decide),
    result.nonminus_low_inter barrier witness target beyond separate .largePlusBefore (by decide),
    result.nonminus_low_inter barrier witness target beyond separate .largePlusAfter (by decide)] at coverage
  simp only [Finset.card_empty, zero_add, add_zero] at coverage
  have quarter := result.quarter_joint_targets barrier witness target ∅ (Finset.disjoint_empty_right _) beyond (by simp)
  have minus := result.hard_joint_targets barrier witness target ∅ (Finset.disjoint_empty_right _) beyond (by simp) .largeMinus
  simp only [Finset.empty_inter, Finset.card_empty, add_zero] at quarter minus
  omega

end BinStretching.FillUpPolicy
