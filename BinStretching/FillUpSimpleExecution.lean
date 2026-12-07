module

public import BinStretching.FillUpFFExecution
public import BinStretching.FillUpPreparedAdministrative

/-! # Existing First Fit bins, Stage-1 large items, and immediate removals -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

section

variable {m : ℕ} {ε initialΦ : ℝ} {initial ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ}
  (classes : Classes m)
  (r : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources xs)
  (geometry : Geometry ε initial ignored unused classes) (hε : Admissible ε)

include hε

theorem Prepared.ff_pack_classified (kind : FFKind) (x : ℝ) (nonneg : 0 ≤ x)
    (within : x ≤ r.state.base.physical.packing.Φ) (sizeBound : x ≤ 12)
    (selected : (classify ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x).ff = some kind)
    (j : Fin (r.state.layout.methods.ff kind).state.opened)
    (found : ffSearch initial (fun _ => 18 - 2 * ε) r.state kind x = some j) :
    ∃ r' : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources (x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing
        ((r.state.layout.ffBinding kind).address j) x ∧
      ActionTrace initial (fun _ => 18 - 2 * ε) ignored ε r.state r.firstUse [x]
        [.ffPack kind j.val ((r.state.layout.ffBinding kind).address j)] r'.state r'.firstUse := by
  have props := ItemKind.ff_properties _ (classify_range _ _ _ x nonneg sizeBound) kind selected
  have size : ∀ i, x ≤ (r.state.layout.methods.ff kind).upper i := by
    cases kind with
    | firstSmall => intro i; rw [(r.state.layout.methods.ff .firstSmall).conditions.1]; exact props.2.1
    | secondSmall => intro i; rw [(r.state.layout.methods.ff .secondSmall).conditions.1]; exact props.2.1
    | easy => intro i; rw [(r.state.layout.methods.ff .easy).conditions.1]; exact props.2.1
    | quarter => intro i; rw [(r.state.layout.methods.ff .quarter).conditions.1]; exact props.2.1
    | large => exact False.elim (props.2.2.1.1 rfl)
    | quarterMinus => intro i; exact props.2.1.trans (r.parameters.2.2.2 i)
  obtain ⟨next, packed, _, _, trace⟩ := r.pack_from_search hε kind props.2.2.1 x nonneg within j found (fun i _ => size i) props.1
  exact ⟨next, packed, trace⟩

theorem Prepared.sources_running (available : r.state.funding.available.Nonempty) : r.state.funding.finished = false := by
  cases done : r.state.funding.finished with
  | false => rfl
  | true =>
    have empty := ((r.run.invariants hε).1.invariants.1.components.2.components.2.all_assigned done).1
    exact False.elim (available.ne_empty empty)

include geometry

theorem Prepared.large_open (x : ℝ) (_nonneg : 0 ≤ x) (within : x ≤ r.state.base.physical.packing.Φ)
    (range : ItemKind.large.range ε (beta ε classes.betaInitial r.state.base.table.stage) x r.state.base.table.stage)
    (b : Fin m) (unusedNow : b ∈ r.state.base.physical.pool.unused)
    (untouched : b ∉ r.state.base.physical.pool.touched) (inside : b ∈ r.state.base.physical.pool.special)
    (available : 3 ≤ r.state.funding.available.card) :
    ∃ r' : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources (x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing b x ∧
      ActionTrace initial (fun _ => 18 - 2 * ε) ignored ε r.state r.firstUse [x] [.large b] r'.state r'.firstUse := by
  have inv := (r.run.invariants hε).1.invariants.1
  have level := geometry.initialBound b (inv.from_initial.pool_steps.unused_subset unusedNow)
  have room := r.run.ff_room hε .large b untouched (r.parameters.1 .large).ge
  let j : Fin (r.state.layout.methods.ff .large).n := ⟨(r.state.layout.methods.ff .large).state.opened, room⟩
  obtain ⟨funding, funds⟩ := OpeningFunding.large_exists r.state.funding
    (r.sources_running classes hε (Finset.card_pos.mp (by omega))) available
  have empty : r.state.base.physical.packing.bins b = [] := by
    by_contra hn
    exact untouched ((inv.components.1.physical.components.2.2 b).mpr hn)
  have fit : initial b + (r.state.base.physical.packing.bins b).sum + x ≤ 18 - 2 * ε := by
    rw [empty, List.sum_nil]
    linarith [range.2.1, hε.1]
  have current : FFKind.current .large r.state.base.table.stage := by intro _; exact range.2.2
  let a := FFOpening.large_one_item inv hε r.parameters.2.1 j x rfl range.1.le range.2.1 b
    unusedNow untouched inside (by rw [r.parameters.2.2.1]; exact geometry.ignoredNonneg b)
    within fit (r.run.toMethodRun.active_bindings .large current)
    (by rw [range.2.2]; decide) funding funds
  obtain ⟨next, packed, _, trace⟩ := r.ff_open_exists hε a (by intro observed; exact False.elim (observed rfl))
    (by intro h; cases h) (by intro h; rcases h with h | h <;> cases h)
  exact ⟨next, packed, trace⟩

omit geometry in
theorem Prepared.immediate_open (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ r.state.base.physical.packing.Φ)
    (b : Fin m) (unusedNow : b ∈ r.state.base.physical.pool.unused)
    (untouched : b ∉ r.state.base.physical.pool.touched)
    (lower : 9 - ε ≤ x) (fit : initial b + x ≤ 18 - 2 * ε)
    (top : b ∉ r.state.base.physical.pool.special → 10 + 6 * ε ≤ x) :
    ∃ r' : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources (x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing b x ∧
      ActionTrace initial (fun _ => 18 - 2 * ε) ignored ε r.state r.firstUse [x] [.immediate b] r'.state r'.firstUse := by
  have inv := (r.run.invariants hε).1.invariants.1
  have empty : r.state.base.physical.packing.bins b = [] := by
    by_contra hn
    exact untouched ((inv.components.1.physical.components.2.2 b).mpr hn)
  let a : ImmediateOpening initial (fun _ => 18 - 2 * ε) ignored r.state := {
    bin := b, x := x, lower := lower, nonneg := nonneg, within := within,
    fits := by rw [empty, List.sum_nil, add_zero]; exact fit,
    unused := unusedNow, untouched := untouched, fresh := inv.fresh_of_untouched b untouched, top := top }
  obtain ⟨pool, batch⟩ := BinPool.RemovalBatch.exists {b} (BinPool.touch r.state.base.physical.pool b)
    (by simpa [BinPool.touch] using unusedNow) (by simp [BinPool.touch])
  exact ⟨r.advance hε (.immediate a pool batch) trivial trivial trivial trivial, rfl, (Operation.immediate a pool batch).trace trivial r.firstUse⟩

end
end BinStretching.FillUpPolicy
