module

public import BinStretching.FillUpPrepared

/-! # Bind a newly selected physical bin without a predetermined profile -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

section

variable {m : ℕ} {ε initialΦ β₀ : ℝ} {initial ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ}

theorem Prepared.open_planned
    (r : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε β₀ unused special sources xs)
    (hε : Admissible ε) (kind : FFKind) (observed : kind.observed r.state.base.table.stage)
    (plan : (r.state.layout.methods.ff kind).Replan)
    (upper : kind = .quarterMinus → ∀ i, quarterUpper ε (beta ε β₀ r.state.base.table.stage) ≤ plan.upper i)
    (j : Fin (r.state.layout.methods.ff kind).n) (next : j.val = (r.state.layout.methods.ff kind).state.opened)
    (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ r.state.base.physical.packing.Φ)
    (size : ∀ i, x ≤ plan.upper i) (lower : kind.itemLower ε x)
    (bin : Fin m) (unusedNow : bin ∈ r.state.base.physical.pool.unused)
    (untouched : bin ∉ r.state.base.physical.pool.touched)
    (release : plan.released j ≤ ignored bin) (cap : plan.capacity j = 18 - 2 * ε - initial bin)
    (fits : initial bin + (r.state.base.physical.packing.bins bin).sum + x ≤ 18 - 2 * ε)
    (missing : ffSearch initial (fun _ => 18 - 2 * ε) r.state kind x = none)
    (enabled : kind.keep ≤ FillUpStages.activeQuota r.state.base.table.stage kind.tableKind)
    (inside : kind.tableKind ∉ FillUpStages.outsideKinds → bin ∈ r.state.base.physical.pool.special)
    (funding : StageOneFunding.State m) (funds : OpeningFunding kind r.state.funding funding)
    (role : kind = .quarterMinus → bin ∉ r.state.base.physical.pool.special → j.val % 4 = 3)
    (leftmost : kind = .firstSmall ∨ kind = .quarter →
      ∀ b ∈ fresh r.state.base.physical.pool, bin ≤ b) :
    ∃ r' : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε β₀ unused special sources (x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing bin x ∧
      r'.state.funding = funding ∧
      ActionTrace initial (fun _ => 18 - 2 * ε) ignored ε r.state r.firstUse [x] [.ffOpen kind bin] r'.state r'.firstUse := by
  have rejection := ffSearch_none initial (fun _ => 18 - 2 * ε) r.state kind x missing
  cases kind <;> try exact False.elim (observed.1 rfl)
  all_goals
    let r₀ := r.replan hε _ plan observed.1 upper
    let a := FFOpening.from_physical (r₀.run.invariants hε).1.invariants.1
      (r₀.run.exact_bindings hε _ observed) j x next nonneg (fun i _ => size i) lower
      bin unusedNow untouched release cap.symm within fits rejection
      (r₀.run.toMethodRun.active_bindings _ observed.current) enabled inside funding funds
    obtain ⟨r', packed, funded, trace⟩ := r₀.ff_open_exists hε a (fun _ => cap.symm) role leftmost
    exact ⟨r', packed, funded, ((Operation.replan (initial := initial) (capacity := fun _ => 18 - 2 * ε) r.state _ plan).trace (by trivial) r.firstUse).trans trace⟩

end
end BinStretching.FillUpPolicy
