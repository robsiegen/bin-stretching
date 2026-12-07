module

public import BinStretching.FillUpStageOneCounts

/-! # Finite bin and weight inequalities for the actual completed groups -/

@[expose] public section

namespace BinStretching.RuleOne

open scoped BigOperators

noncomputable def Methods.groupBinCharge {ε : ℝ} (a : Methods ε) : Family → ℝ
  | .inl .quarterMinus => 4 * ((a.ff .quarterMinus).state.opened / 4 : ℕ)
  | .inr (.inl .quarterPlus) => 5 * ((a.hard .quarterPlus).state.schedule.outside : ℝ)
  | .inr (.inl .largeMinus) => 2 * ((a.hard .largeMinus).state.schedule.outside : ℝ)
  | .inr (.inl k) => (k.ratio ε (a.hard k).β + 1) * ((a.hard k).state.schedule.outside : ℝ)
  | _ => 0

noncomputable def Methods.groupLargeCharge {ε : ℝ} (a : Methods ε) : Family → ℝ
  | .inr (.inl .largeMinus) => 3 * ((a.hard .largeMinus).state.schedule.outside : ℝ)
  | .inr (.inl .largePlusBefore) => (HardKind.largePlusBefore.ratio ε (a.hard .largePlusBefore).β + 2) *
      ((a.hard .largePlusBefore).state.schedule.outside : ℝ)
  | .inr (.inl .largePlusAfter) => (HardKind.largePlusAfter.ratio ε (a.hard .largePlusAfter).β + 2) *
      ((a.hard .largePlusAfter).state.schedule.outside : ℝ)
  | _ => 0

def groupBinError : Family → ℕ
  | .inr (.inl .quarterPlus) | .inr (.inl .largePlusBefore) | .inr (.inl .largePlusAfter) => 3
  | _ => 0

def groupLargeError : Family → ℕ
  | .inr (.inl .largePlusBefore) | .inr (.inl .largePlusAfter) => 3
  | _ => 0

theorem groupBinError_sum : (∑ k, groupBinError k) = 9 := by decide

theorem groupLargeError_sum : (∑ k, groupLargeError k) = 6 := by decide

theorem HardMethod.largePlus_counts {ε : ℝ} {kind : HardKind} (hε : Admissible ε)
    (a : HardMethod ε kind) (plus : kind = .largePlusBefore ∨ kind = .largePlusAfter) :
    (kind.ratio ε a.β + 1) * (a.state.schedule.outside : ℝ) ≤ a.removed + 3 ∧
    (kind.ratio ε a.β + 2) * (a.state.schedule.outside : ℝ) ≤ a.items.length + 3 := by
  have range : 1 ≤ kind.ratio ε a.β ∧ kind.ratio ε a.β < 3 := by
    rcases plus with rfl | rfl
    all_goals exact largePlus_ratio_bounds hε (by simpa using a.beta_lower) a.beta_upper
  have counted := a.large_quota_counts (by rcases plus with rfl | rfl <;> decide) range.1
  constructor <;> linarith [counted.1, counted.2, range.2]

theorem Methods.group_bin_bound {ε : ℝ} (a : Methods ε) (hε : Admissible ε) (k : Family) :
    a.groupBinCharge k ≤ (a.laterBinCharge k : ℝ) + groupBinError k := by
  rcases k with k | (k | k)
  · cases k <;> simp only [Methods.groupBinCharge, Methods.laterBinCharge, Methods.binCharge,
      groupBinError, true_or, or_true, ite_true, Nat.cast_zero, add_zero]
    all_goals try positivity
    exact_mod_cast (show 4 * ((a.ff .quarterMinus).state.opened / 4) ≤ (a.ff .quarterMinus).state.opened from
      by simpa [Nat.mul_comm] using Nat.div_mul_le_self (a.ff .quarterMinus).state.opened 4)
  · cases k
    · change 5 * ((a.hard .quarterPlus).state.schedule.outside : ℝ) ≤ (a.hard .quarterPlus).removed + 3
      exact_mod_cast (a.hard .quarterPlus).quarterPlus_bins
    · simpa [Methods.groupBinCharge, Methods.laterBinCharge, Methods.binCharge, groupBinError] using (show 2 * ((a.hard .largeMinus).state.schedule.outside : ℝ) ≤ (a.hard .largeMinus).removed by exact_mod_cast (a.hard .largeMinus).largeMinus_counts.1)
    · exact ((a.hard .largePlusBefore).largePlus_counts hε (Or.inl rfl)).1
    · exact ((a.hard .largePlusAfter).largePlus_counts hε (Or.inr rfl)).1
  · simp [Methods.groupBinCharge, Methods.laterBinCharge, groupBinError]

theorem Methods.group_large_bound {ε : ℝ} (a : Methods ε) (hε : Admissible ε) (k : Family) :
    a.groupLargeCharge k ≤ (a.laterLargeCharge k : ℝ) + groupLargeError k := by
  rcases k with k | (k | k)
  · cases k <;> simp [Methods.groupLargeCharge, Methods.laterLargeCharge, groupLargeError]
  · cases k
    · simp [Methods.groupLargeCharge, Methods.laterLargeCharge, Methods.largeCharge, groupLargeError]
    · simpa [Methods.groupLargeCharge, Methods.laterLargeCharge, Methods.largeCharge, groupLargeError] using (show 3 * ((a.hard .largeMinus).state.schedule.outside : ℝ) ≤ (a.hard .largeMinus).items.length by exact_mod_cast (a.hard .largeMinus).largeMinus_counts.2)
    · exact ((a.hard .largePlusBefore).largePlus_counts hε (Or.inl rfl)).2
    · exact ((a.hard .largePlusAfter).largePlus_counts hε (Or.inr rfl)).2
  · simp [Methods.groupLargeCharge, Methods.laterLargeCharge, groupLargeError]

theorem Methods.group_bin_sum_bound {ε : ℝ} (a : Methods ε) (hε : Admissible ε) :
    (∑ k, a.groupBinCharge k) ≤ ((∑ k, a.laterBinCharge k : ℕ) : ℝ) + 9 := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun k _ => a.group_bin_bound hε k)
  simpa only [Finset.sum_add_distrib, ← Nat.cast_sum, groupBinError_sum, Nat.cast_ofNat] using bound

theorem Methods.group_large_sum_bound {ε : ℝ} (a : Methods ε) (hε : Admissible ε) :
    (∑ k, a.groupLargeCharge k) ≤ ((∑ k, a.laterLargeCharge k : ℕ) : ℝ) + 6 := by
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun k _ => a.group_large_bound hε k)
  simpa only [Finset.sum_add_distrib, ← Nat.cast_sum, groupLargeError_sum, Nat.cast_ofNat] using bound

end BinStretching.RuleOne

namespace BinStretching.Starting

open scoped BigOperators
open FillUpPolicy RuleOne RuleOne.Controller

theorem Result.fillUp_group_bin_inequality {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder) :
    4 / 3 * (fill.final.prepared.state.largeSourceCount : ℝ) +
      2 * ((fill.final.prepared.state.layout.methods.ff .quarter).state.opened : ℝ) +
      (∑ k, fill.final.prepared.state.layout.methods.groupBinCharge k) ≤
      (m : ℝ) - count result.final.tag Tag.heavyComplete + 29 / 3 := by
  have base := result.fillUp_stageOne_bin_inequality hε initialΦ fill
  have groups := fill.final.prepared.state.layout.methods.group_bin_sum_bound hε
  linarith

theorem Result.fillUp_group_weight_inequality {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future)) :
    4 / 3 * (fill.final.prepared.state.largeSourceCount : ℝ) +
      ((fill.final.prepared.state.layout.methods.ff .quarter).state.opened : ℝ) +
      (∑ k, fill.final.prepared.state.layout.methods.groupLargeCharge k) ≤
      (m : ℝ) - count result.final.tag Tag.heavyComplete + 20 / 3 := by
  have base := result.fillUp_stageOne_weight_inequality hε initialΦ fill feasible
  have groups := fill.final.prepared.state.layout.methods.group_large_sum_bound hε
  linarith

end BinStretching.Starting
