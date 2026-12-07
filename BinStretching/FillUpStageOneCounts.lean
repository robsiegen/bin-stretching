module

public import BinStretching.StartingExecutionBudget
public import BinStretching.FillUpOwnershipCoverage

/-! # The paper's Stage-1 coefficients, including the unfinished funding tail -/

@[expose] public section

namespace BinStretching.RuleOne

open scoped BigOperators

def Methods.laterBinCharge {ε : ℝ} (a : Methods ε) (k : Family) : ℕ :=
  if k = .inl .large ∨ k = .inl .quarter then 0 else a.binCharge k

def Methods.laterLargeCharge {ε : ℝ} (a : Methods ε) (k : Family) : ℕ :=
  if k = .inl .large then 0 else a.largeCharge k

theorem Methods.binCharge_split {ε : ℝ} (a : Methods ε) :
    (∑ k, a.binCharge k) = (a.ff .large).state.opened + (a.ff .quarter).state.opened + ∑ k, a.laterBinCharge k := by
  have point (k : Family) : a.binCharge k =
      (if k = .inl .large then (a.ff .large).state.opened else 0) +
      (if k = .inl .quarter then (a.ff .quarter).state.opened else 0) + a.laterBinCharge k := by
    rcases k with k | (k | k)
    · cases k <;> simp [Methods.binCharge, Methods.laterBinCharge]
    · simp [Methods.laterBinCharge]
    · simp [Methods.laterBinCharge]
  simp only [point, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem Methods.largeCharge_split {ε : ℝ} (a : Methods ε) :
    (∑ k, a.largeCharge k) = (a.ff .large).state.opened + ∑ k, a.laterLargeCharge k := by
  have point (k : Family) : a.largeCharge k =
      (if k = .inl .large then (a.ff .large).state.opened else 0) + a.laterLargeCharge k := by
    rcases k with k | (k | k)
    · cases k <;> simp [Methods.largeCharge, Methods.laterLargeCharge]
    · simp [Methods.laterLargeCharge]
    · simp [Methods.laterLargeCharge]
  simp only [point, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

namespace Controller

def State.largeSourceCount {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : ℕ :=
  3 * s.funding.largeBins + s.funding.tailCredits

theorem MethodRun.funding_counts {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (run : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε) :
    s.funding.available.card + (s.layout.methods.ff .quarter).state.opened +
      3 * (s.layout.methods.ff .large).state.opened + s.funding.tailCredits = sources.card ∧
      s.funding.tailCredits ≤ 2 ∧
      s.largeSourceCount = 3 * (s.layout.methods.ff .large).state.opened + s.funding.tailCredits := by
  have controller := (run.invariants hε).1.invariants.1
  have funding := controller.components.2.components.2
  have counts := funding.counts.1
  have tail : s.funding.tailCredits < 3 := funding.valid.2.2.2.1
  rw [controller.valid.2.2.1, controller.valid.2.2.2] at counts
  refine ⟨counts, by omega, ?_⟩
  simp only [State.largeSourceCount, controller.valid.2.2.2]

end Controller
end BinStretching.RuleOne

namespace BinStretching.Starting

open scoped BigOperators
open FillUpPolicy RuleOne RuleOne.Controller

theorem Result.fillUp_stageOne_bin_inequality {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder) :
    4 / 3 * (fill.final.prepared.state.largeSourceCount : ℝ) +
      2 * ((fill.final.prepared.state.layout.methods.ff .quarter).state.opened : ℝ) +
      ((∑ k, fill.final.prepared.state.layout.methods.laterBinCharge k : ℕ) : ℝ) ≤
      (m : ℝ) - count result.final.tag Tag.heavyComplete + 2 / 3 := by
  have budget := result.fillUp_bin_budget hε initialΦ fill
  rw [Methods.binCharge_split] at budget
  have counts := fill.final.prepared.run.toMethodRun.funding_counts hε
  have budgetReal : ((fill.final.prepared.state.layout.methods.ff .large).state.opened : ℝ) +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      ((∑ k, fill.final.prepared.state.layout.methods.laterBinCharge k : ℕ) : ℝ) +
      (result.liveCredit hε).sources.card + count result.final.tag Tag.heavyComplete ≤ m := by exact_mod_cast budget
  have counted : (fill.final.prepared.state.funding.available.card : ℝ) +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      3 * (fill.final.prepared.state.layout.methods.ff .large).state.opened +
      fill.final.prepared.state.funding.tailCredits = (result.liveCredit hε).sources.card := by exact_mod_cast counts.1
  have tail : (fill.final.prepared.state.funding.tailCredits : ℝ) ≤ 2 := by exact_mod_cast counts.2.1
  have sources : (fill.final.prepared.state.largeSourceCount : ℝ) =
      3 * (fill.final.prepared.state.layout.methods.ff .large).state.opened + fill.final.prepared.state.funding.tailCredits := by
    exact_mod_cast counts.2.2
  have available : (0 : ℝ) ≤ fill.final.prepared.state.funding.available.card := Nat.cast_nonneg _
  linarith

theorem Result.fillUp_stageOne_weight_inequality {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future)) :
    4 / 3 * (fill.final.prepared.state.largeSourceCount : ℝ) +
      ((fill.final.prepared.state.layout.methods.ff .quarter).state.opened : ℝ) +
      ((∑ k, fill.final.prepared.state.layout.methods.laterLargeCharge k : ℕ) : ℝ) ≤
      (m : ℝ) - count result.final.tag Tag.heavyComplete + 2 / 3 := by
  have budget := result.fillUp_weight_budget hε initialΦ fill feasible
  rw [Methods.largeCharge_split] at budget
  have counts := fill.final.prepared.run.toMethodRun.funding_counts hε
  have budgetReal : ((fill.final.prepared.state.layout.methods.ff .large).state.opened : ℝ) +
      ((∑ k, fill.final.prepared.state.layout.methods.laterLargeCharge k : ℕ) : ℝ) +
      (result.liveCredit hε).sources.card + count result.final.tag Tag.heavyComplete ≤ m := by exact_mod_cast budget
  have counted : (fill.final.prepared.state.funding.available.card : ℝ) +
      (fill.final.prepared.state.layout.methods.ff .quarter).state.opened +
      3 * (fill.final.prepared.state.layout.methods.ff .large).state.opened +
      fill.final.prepared.state.funding.tailCredits = (result.liveCredit hε).sources.card := by exact_mod_cast counts.1
  have tail : (fill.final.prepared.state.funding.tailCredits : ℝ) ≤ 2 := by exact_mod_cast counts.2.1
  have sources : (fill.final.prepared.state.largeSourceCount : ℝ) =
      3 * (fill.final.prepared.state.layout.methods.ff .large).state.opened + fill.final.prepared.state.funding.tailCredits := by
    exact_mod_cast counts.2.2
  have available : (0 : ℝ) ≤ fill.final.prepared.state.funding.available.card := Nat.cast_nonneg _
  linarith

end BinStretching.Starting
