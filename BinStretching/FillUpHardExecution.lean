module

public import BinStretching.FillUpHardDestination
public import BinStretching.FillUpPrepared

/-! # Constructing the quota insertions selected by the dispatcher -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem HardReady.live_record {m : ℕ} {ε β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (ready : HardReady initial capacity β₀ s) (kind : HardKind)
    (live : hardLive s.base.table.stage kind) :
    (HardEmpty s kind ∧ s.base.table.active kind.tableKind = ∅) ∨
      ∃ b, HardCurrent s kind b ∧ HardBounds initial capacity s kind b ∧
        HardLocation initial ε β₀ s.base.table.stage kind (s.layout.methods.hard kind).state.schedule.phase b := by
  rcases (ready kind).2 with done | waiting | ⟨_, record⟩
  · exact False.elim (live.2 done)
  · exact False.elim (live.1 waiting.1)
  · exact record

section

variable {m : ℕ} {ε initialΦ : ℝ} {initial ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ}
  (classes : Classes m)
  (r : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources xs)
  (geometry : Geometry ε initial ignored unused classes) (hε : Admissible ε)

include geometry hε

theorem Prepared.hard_pack (kind : HardKind) (x : ℝ) (nonneg : 0 ≤ x)
    (within : x ≤ r.state.base.physical.packing.Φ) (sizeBound : x ≤ 12)
    (selected : (classify ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x).hard
      r.state.base.table.stage = some kind)
    (b : Fin m) (binding : HardCurrent r.state kind b)
    (bounds : HardBounds initial (fun _ => 18 - 2 * ε) r.state kind b)
    (location : HardLocation initial ε classes.betaInitial r.state.base.table.stage kind
      (r.state.layout.methods.hard kind).state.schedule.phase b)
    (room : (r.state.layout.methods.hard kind).state.active.length <
      kind.quota (r.state.layout.methods.hard kind).state.schedule.phase) :
    ∃ r' : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources (x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing b x ∧
      ActionTrace initial (fun _ => 18 - 2 * ε) ignored ε r.state r.firstUse [x] [.hardPack kind b] r'.state r'.firstUse := by
  have inv := (r.run.invariants hε).1.invariants.1
  have props := ItemKind.hard_properties hε geometry.betaBound
    (classify_range _ _ _ x nonneg sizeBound) selected
  have level := geometry.initialBound b (inv.from_initial.pool_steps.unused_subset
    (binding.unused inv.components.1.tracked))
  have localBound := quota_capacity props.2.2.2.1 props.2.2.2.2.1 props.2.2.2.2.2 level location
  let quota : ℝ := kind.quota (r.state.layout.methods.hard kind).state.schedule.phase
  have positive : 0 < quota := by
    dsimp [quota]
    exact_mod_cast kind.quota_pos (r.state.layout.methods.hard kind).state.schedule.phase
  let upper := (18 - 2 * ε - initial b) / quota
  have size : x ≤ upper := (le_div_iff₀ positive).mpr (by simpa [mul_comm] using localBound)
  let a : HardPacking initial (fun _ => 18 - 2 * ε) ignored r.state kind := {
    current := b, binding := binding, x := x,
    lower := by rw [(r.hardReady kind).1]; exact props.1,
    nonneg := nonneg, room := room, within := within, upper := upper,
    upper_nonneg := nonneg.trans size,
    sizes := by
      intro y member
      rcases List.mem_cons.mp member with same | old
      · exact same ▸ size
      · exact (le_div_iff₀ positive).mpr (by simpa [mul_comm] using bounds y old),
    capacityQuota := by
      change initial b + quota * ((18 - 2 * ε - initial b) / quota) ≤ 18 - 2 * ε
      rw [mul_div_cancel₀ _ (ne_of_gt positive)]
      linarith }
  exact ⟨r.advance hε (.hardPack a) trivial trivial trivial props.2.1, rfl, (Operation.hardPack a).trace trivial r.firstUse⟩

theorem Prepared.hard_start (kind : HardKind) (x : ℝ) (nonneg : 0 ≤ x)
    (within : x ≤ r.state.base.physical.packing.Φ) (sizeBound : x ≤ 12)
    (selected : (classify ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x).hard
      r.state.base.table.stage = some kind)
    (empty : HardEmpty r.state kind) (tableEmpty : r.state.base.table.active kind.tableKind = ∅)
    (b : Fin m) (destination : HardDestination initial classes r.state kind .special b) :
    ∃ r' : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources (x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing b x ∧
      ActionTrace initial (fun _ => 18 - 2 * ε) ignored ε r.state r.firstUse [x] [.hardStart kind b] r'.state r'.firstUse := by
  have inv := (r.run.invariants hε).1.invariants.1
  have props := ItemKind.hard_properties hε geometry.betaBound
    (classify_range _ _ _ x nonneg sizeBound) selected
  have level := geometry.initialBound b (inv.from_initial.pool_steps.unused_subset destination.unused)
  have bound : (kind.quota .special : ℝ) * x ≤ 18 - 2 * ε - initial b := by linarith [props.2.2.2.1]
  have fresh := inv.fresh_of_untouched b destination.untouched
  have binsEmpty : r.state.base.physical.packing.bins b = [] := by
    by_contra hn
    exact destination.untouched ((inv.components.1.physical.components.2.2 b).mpr hn)
  have fit : initial b + (r.state.base.physical.packing.bins b).sum + x ≤ 18 - 2 * ε := by
    rw [binsEmpty, List.sum_nil]
    have q : (1 : ℝ) ≤ (kind.quota .special : ℝ) := by exact_mod_cast kind.quota_pos .special
    nlinarith
  let a : HardStart initial (fun _ => 18 - 2 * ε) ignored r.state kind := {
    active_empty := by rw [empty.2],
    phase := by rw [empty.2],
    table_empty := tableEmpty, bin := b, unused := destination.unused, untouched := destination.untouched,
    fresh := fresh, empty := binsEmpty, special := destination.choice.mpr rfl, enabled := props.2.2.1,
    x := x, lower := by rw [(r.hardReady kind).1]; exact props.1,
    nonneg := nonneg, within := within, fits := fit }
  exact ⟨r.advance hε (.hardStart a) trivial trivial trivial ⟨props.2.1, bound⟩, rfl, (Operation.hardStart a).trace trivial r.firstUse⟩

theorem Prepared.hard_advance (kind : HardKind) (x : ℝ) (nonneg : 0 ≤ x)
    (within : x ≤ r.state.base.physical.packing.Φ) (sizeBound : x ≤ 12)
    (selected : (classify ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x).hard
      r.state.base.table.stage = some kind)
    (current : Fin m) (binding : HardCurrent r.state kind current)
    (full : (r.state.layout.methods.hard kind).state.active.length =
      kind.quota (r.state.layout.methods.hard kind).state.schedule.phase)
    (b : Fin m) (destination : HardDestination initial classes r.state kind
      (nextGroup (kind.ratio ε (r.state.layout.methods.hard kind).β)
        (r.state.layout.methods.hard kind).state.schedule).phase b) :
    ∃ r' : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources (x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing b x ∧
      ActionTrace initial (fun _ => 18 - 2 * ε) ignored ε r.state r.firstUse [x] [.hardAdvance kind (nextGroup (kind.ratio ε (r.state.layout.methods.hard kind).β)
        (r.state.layout.methods.hard kind).state.schedule) b] r'.state r'.firstUse := by
  have inv := (r.run.invariants hε).1.invariants.1
  have props := ItemKind.hard_properties hε geometry.betaBound
    (classify_range _ _ _ x nonneg sizeBound) selected
  have level := geometry.initialBound b (inv.from_initial.pool_steps.unused_subset destination.unused)
  have bound := quota_capacity props.2.2.2.1 props.2.2.2.2.1 props.2.2.2.2.2 level destination.location
  have fresh := inv.fresh_of_untouched b destination.untouched
  have binsEmpty : r.state.base.physical.packing.bins b = [] := by
    by_contra hn
    exact destination.untouched ((inv.components.1.physical.components.2.2 b).mpr hn)
  let a : HardAdvance initial (fun _ => 18 - 2 * ε) ignored r.state kind := {
    current := current, binding := binding,
    next := nextGroup (kind.ratio ε (r.state.layout.methods.hard kind).β) (r.state.layout.methods.hard kind).state.schedule,
    order := nextGroup_step _ _, full := full,
    bin := b, unused := destination.unused, untouched := destination.untouched, fresh := fresh, empty := binsEmpty,
    choice := destination.choice, enabled := props.2.2.1, x := x,
    lower := by rw [(r.hardReady kind).1]; exact props.1,
    nonneg := nonneg, within := within, upper := x, upper_nonneg := nonneg,
    size := le_rfl, capacityQuota := by linarith }
  obtain ⟨pool, _, _, _, batch⟩ := inv.components.1.tracked.open_exists inv.components.1.physical inv.components.1.table
    kind.tableKind b x nonneg within a.fits destination.unused destination.untouched {b} (by simp) (by simp)
    (by simpa using props.2.2.1) (fun hn => False.elim (hn kind.outside))
  exact ⟨r.advance hε (.hardAdvance a pool batch) trivial trivial trivial ⟨props.2.1, destination.location⟩, rfl, (Operation.hardAdvance a pool batch).trace trivial r.firstUse⟩

end
end BinStretching.FillUpPolicy
