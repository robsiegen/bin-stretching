module

public import BinStretching.FillUpJointCoverage
public import BinStretching.FillUpCoarseExhaustion

/-! # The finite Stage-4 potential from disjoint actual target sets

Every target lies after one surviving untouched nonempty non-pair bin.
Grouping the targets before applying the quota bounds prevents charging
one outside group to both a low bin and an initially empty bin.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
open scoped BigOperators

theorem Result.bounded_family_beyond_coverage {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty)
    (target : Finset (Fin m)) (beyond : ∀ b ∈ target, barrier < b)
    (kind : Family) (bounded : BoundedFamily kind) :
    target ∩ result.final.prepared.state.layout.owned kind = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b member
  obtain ⟨selected, owned⟩ := Finset.mem_inter.mp member
  have earlier := result.bounded_ownership barrier witness notPair nonempty kind bounded b owned
  exact (not_lt_of_ge earlier) (beyond b selected)

theorem Result.grouped_beyond_coverage {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty)
    (target : Finset (Fin m)) (beyond : ∀ b ∈ target, barrier < b)
    (origin : target ⊆ unused) (touched : target ⊆ result.final.prepared.state.base.physical.pool.touched) :
    target.card ≤
      (target ∩ result.final.prepared.state.layout.owned (.inl .quarterMinus)).card +
      ∑ kind : HardKind, (target ∩ result.final.prepared.state.layout.hardOwned kind).card := by
  have coverage := result.final.prepared.run.toMethodRun.coverage_bound
    result.assumptions.admissible target origin touched
  have ff (kind : FFKind) :
      (target ∩ result.final.prepared.state.layout.owned (.inl kind)).card =
      if kind = .quarterMinus then
        (target ∩ result.final.prepared.state.layout.owned (.inl .quarterMinus)).card else 0 := by
    by_cases same : kind = .quarterMinus
    · subst kind; simp
    · rw [result.bounded_family_beyond_coverage barrier witness notPair nonempty target beyond (.inl kind) same]
      simp [same]
  have immediate (kind : Unit) :
      (target ∩ result.final.prepared.state.layout.owned (.inr (.inr kind))).card = 0 := by
    rw [result.bounded_family_beyond_coverage barrier witness notPair nonempty target beyond (.inr (.inr kind)) trivial]
    rfl
  have ffEq := funext ff
  simp only [Fintype.sum_sum_type] at coverage
  rw [ffEq] at coverage
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    immediate, Finset.sum_const_zero, add_zero] at coverage
  simpa only [Layout.owned] using coverage

theorem Result.beyond_group_count {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty)
    (target : Finset (Fin m)) (beyond : ∀ b ∈ target, barrier < b)
    (origin : target ⊆ unused) (touched : target ⊆ result.final.prepared.state.base.physical.pool.touched) :
    target.card ≤ result.final.prepared.state.layout.methods.outsideGroupCount + 4 := by
  have coverage := result.grouped_beyond_coverage barrier witness notPair nonempty target beyond origin touched
  have quarter := result.quarter_joint_targets barrier witness target ∅ (Finset.disjoint_empty_right _)
    beyond (by simp)
  simp only [Finset.empty_inter, Finset.card_empty, add_zero] at quarter
  have hard := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    result.hard_joint_targets barrier witness target ∅ (Finset.disjoint_empty_right _) beyond (by simp) k)
  have card : Fintype.card HardKind = 4 := by decide
  simp only [Finset.empty_inter, Finset.card_empty, add_zero, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, card, smul_eq_mul, mul_one] at hard
  change target.card ≤ _ / 4 + (∑ k : HardKind, _) + 4
  omega

theorem Result.joint_group_count {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (exhausted : Exhausted classes result.final.prepared.state)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty)
    (low : Finset (Fin m)) (separate : Disjoint low classes.empty)
    (beyond : ∀ b ∈ low, barrier < b) (origin : low ⊆ unused)
    (touched : low ⊆ result.final.prepared.state.base.physical.pool.touched) :
    low.card + classes.empty.card ≤ result.final.prepared.state.layout.methods.outsideGroupCount + 4 := by
  rw [← Finset.card_union_of_disjoint separate]
  apply result.beyond_group_count barrier witness notPair nonempty (low ∪ classes.empty)
  · intro b member
    exact (Finset.mem_union.mp member).elim (beyond b) (result.empty_beyond barrier witness nonempty b)
  · exact Finset.union_subset origin result.assumptions.emptyInitial
  · exact Finset.union_subset touched exhausted

end BinStretching.FillUpPolicy

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller

theorem Result.fillUp_joint_potential {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ (liveClasses ε result.final).pairs)
    (nonempty : barrier ∉ (liveClasses ε result.final).empty)
    (low : Finset (Fin (liveBins ε result.final).card))
    (separate : Disjoint low (liveClasses ε result.final).empty)
    (beyond : ∀ b ∈ low, barrier < b) (origin : low ⊆ liveUnused ε result.final)
    (touched : low ⊆ fill.final.prepared.state.base.physical.pool.touched) :
    20 * ((fill.final.prepared.state.largeSourceCount : ℝ) +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened + low.card) +
      36 * ((liveClasses ε result.final).empty.card : ℝ) ≤
      15 * ((m : ℝ) - count result.final.tag Tag.heavyComplete) + 271 := by
  have bins := result.fillUp_group_bin_inequality hε initialΦ fill
  have weight := result.fillUp_group_weight_inequality hε initialΦ fill feasible
  have groups := fill.final.prepared.state.layout.methods.coarse_group_potential hε
  have coverage : (low.card : ℝ) + (liveClasses ε result.final).empty.card ≤
      (fill.final.prepared.state.layout.methods.outsideGroupCount : ℝ) + 4 := by
    exact_mod_cast fill.joint_group_count exhausted barrier witness notPair nonempty low separate beyond origin touched
  have quarters : (0 : ℝ) ≤ (fill.final.prepared.state.layout.methods.ff .quarter).state.opened := Nat.cast_nonneg _
  have lows : (0 : ℝ) ≤ low.card := Nat.cast_nonneg _
  linarith

end BinStretching.Starting
