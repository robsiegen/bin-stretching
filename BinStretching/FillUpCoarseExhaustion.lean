module

public import BinStretching.FillUpQuarterCoverage
public import BinStretching.StartingVolumeSum
public import BinStretching.StartingMarkedLevels

/-! # The coarse exhaustion bound follows from the actual execution counters -/

@[expose] public section

namespace BinStretching.RuleOne

open scoped BigOperators

def Methods.outsideGroupCount {ε : ℝ} (a : Methods ε) : ℕ :=
  (a.ff .quarterMinus).state.opened / 4 + ∑ k : HardKind, (a.hard k).state.schedule.outside

theorem Methods.coarse_group_potential {ε : ℝ} (a : Methods ε) (hε : Admissible ε) :
    12 * (a.outsideGroupCount : ℝ) ≤ 3 * (∑ k, a.groupBinCharge k) + 2 * (∑ k, a.groupLargeCharge k) := by
  let groups : Family → ℕ := fun k => match k with
    | .inl .quarterMinus => (a.ff .quarterMinus).state.opened / 4
    | .inr (.inl k) => (a.hard k).state.schedule.outside
    | _ => 0
  have point (k : Family) : 12 * (groups k : ℝ) ≤ 3 * a.groupBinCharge k + 2 * a.groupLargeCharge k := by
    rcases k with k | (k | k)
    · cases k <;> simp [groups, Methods.groupBinCharge, Methods.groupLargeCharge]
      ring_nf
      rfl
    · cases k
      · simp only [groups, Methods.groupBinCharge, Methods.groupLargeCharge]
        nlinarith [Nat.cast_nonneg (α := ℝ) (a.hard .quarterPlus).state.schedule.outside]
      · simp only [groups, Methods.groupBinCharge, Methods.groupLargeCharge]
        ring_nf
        rfl
      · have ratio := (largePlus_ratio_bounds hε (by simpa using (a.hard .largePlusBefore).beta_lower) (a.hard .largePlusBefore).beta_upper).1
        have nonneg : (0 : ℝ) ≤ (a.hard .largePlusBefore).state.schedule.outside := Nat.cast_nonneg _
        dsimp [groups, Methods.groupBinCharge, Methods.groupLargeCharge, HardKind.ratio]
        nlinarith [mul_nonneg (sub_nonneg.mpr ratio) nonneg]
      · have ratio := (largePlus_ratio_bounds hε (by simpa using (a.hard .largePlusAfter).beta_lower) (a.hard .largePlusAfter).beta_upper).1
        have nonneg : (0 : ℝ) ≤ (a.hard .largePlusAfter).state.schedule.outside := Nat.cast_nonneg _
        dsimp [groups, Methods.groupBinCharge, Methods.groupLargeCharge, HardKind.ratio]
        nlinarith [mul_nonneg (sub_nonneg.mpr ratio) nonneg]
    · simp [groups, Methods.groupBinCharge, Methods.groupLargeCharge]
  have sumGroups : (∑ k, groups k) = a.outsideGroupCount := by
    have ff : (fun k : FFKind => groups (.inl k)) =
        (fun k => if k = .quarterMinus then (a.ff .quarterMinus).state.opened / 4 else 0) := by
      funext k; cases k <;> simp [groups]
    simp only [Fintype.sum_sum_type]
    rw [ff]
    simp [groups, Methods.outsideGroupCount]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun k _ => point k)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, sumGroups] using total

end BinStretching.RuleOne

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
open scoped BigOperators

theorem Result.exhausted_group_count {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (exhausted : Exhausted classes result.final.prepared.state)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty) :
    classes.empty.card ≤ result.final.prepared.state.layout.methods.outsideGroupCount + 4 := by
  have covered := result.grouped_empty_coverage exhausted barrier witness notPair nonempty
  change classes.empty.card ≤
    (classes.empty ∩ result.final.prepared.state.layout.owned (.inl .quarterMinus)).card +
    (∑ k : HardKind, (classes.empty ∩ result.final.prepared.state.layout.hardOwned k).card) at covered
  have quarter := result.quarter_empty_count barrier witness nonempty
  have hard := Finset.sum_le_sum (s := Finset.univ) (fun k _ => result.hard_empty_count barrier witness nonempty k)
  have card : Fintype.card HardKind = 4 := by decide
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card, smul_eq_mul, mul_one] at hard
  change classes.empty.card ≤ _ / 4 + (∑ k : HardKind, _) + 4
  change _ ≤ (∑ k : HardKind, (result.final.prepared.state.layout.methods.hard k).state.schedule.outside) + 4 at hard
  omega

end BinStretching.FillUpPolicy

namespace BinStretching.Starting

open RuleOne RuleOne.Controller FillUpPolicy

theorem Result.fillUp_coarse_exhaustion {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ (liveClasses ε result.final).pairs)
    (nonempty : barrier ∉ (liveClasses ε result.final).empty) :
    12 * ((liveClasses ε result.final).empty.card : ℝ) ≤
      5 * ((m : ℝ) - count result.final.tag Tag.heavyComplete) + 271 / 3 := by
  have bins := result.fillUp_group_bin_inequality hε initialΦ fill
  have weight := result.fillUp_group_weight_inequality hε initialΦ fill feasible
  have groups := fill.final.prepared.state.layout.methods.coarse_group_potential hε
  have coverage : ((liveClasses ε result.final).empty.card : ℝ) ≤
      (fill.final.prepared.state.layout.methods.outsideGroupCount : ℝ) + 4 := by
    exact_mod_cast fill.exhausted_group_count exhausted barrier witness notPair nonempty
  have sources : (0 : ℝ) ≤ fill.final.prepared.state.largeSourceCount := Nat.cast_nonneg _
  have quarters : (0 : ℝ) ≤ (fill.final.prepared.state.layout.methods.ff .quarter).state.opened := Nat.cast_nonneg _
  linarith

theorem Result.enough_regular_at_exhaustion {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ (liveClasses ε result.final).pairs)
    (nonempty : barrier ∉ (liveClasses ε result.final).empty)
    (large : 91 ≤ m - count result.final.tag Tag.heavyComplete) :
    tagCount result.final.tag .empty ≤ count result.final.tag Tag.regular := by
  have coarse := result.fillUp_coarse_exhaustion hε initialΦ fill feasible exhausted barrier witness notPair nonempty
  have empty : (liveClasses ε result.final).empty.card = tagCount result.final.tag .empty := by
    rw [result.liveClasses_empty_card]
    simp [fillUpClasses, Classes.fromAccountingOrder, selected_card, tagCount]
  rw [empty] at coarse
  have partition := regular_heavy_empty_partition result.final.tag
  have partitionReal : (count result.final.tag Tag.regular : ℝ) + count result.final.tag Tag.heavyComplete +
      tagCount result.final.tag .empty = m := by exact_mod_cast partition
  have mass : (91 : ℝ) ≤ (m : ℝ) - count result.final.tag Tag.heavyComplete := by
    have nat : 91 + count result.final.tag Tag.heavyComplete ≤ m := by omega
    have real : (91 : ℝ) + count result.final.tag Tag.heavyComplete ≤ m := by exact_mod_cast nat
    linarith
  have bound : (tagCount result.final.tag .empty : ℝ) ≤ count result.final.tag Tag.regular := by linarith
  exact_mod_cast bound

theorem Result.empty_le_lowLevel_at_exhaustion {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future))
    (exhausted : Exhausted (liveClasses ε result.final) fill.final.prepared.state)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ (liveClasses ε result.final).pairs)
    (nonempty : barrier ∉ (liveClasses ε result.final).empty)
    (large : 91 ≤ m - count result.final.tag Tag.heavyComplete)
    (lowBeta : (fillUpClasses ε result.final).betaInitial ≤ (9 - ε) / 2) :
    tagCount result.final.tag .empty ≤ (lowLevelBins ε result.final).card :=
  empty_le_lowLevel_of_lowBeta result.final hε lowBeta
    (result.enough_regular_at_exhaustion hε initialΦ fill feasible exhausted barrier witness notPair nonempty large)

end BinStretching.Starting
