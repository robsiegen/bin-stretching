module

public import BinStretching.FillUpDestination
public import BinStretching.FillUpOnlineOpening

/-! # First Fit dispatch uses only the chosen physical bin and current input

The method profile, local rejection witnesses, freshness and active-table
agreement are constructed internally. Starting-phase geometry remains an
explicit input, as it is for the fill-up phase in the paper.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem ItemKind.ff_properties {ε β x : ℝ} {stage : FillUpStages.Stage} (item : ItemKind)
    (range : item.range ε β x stage) (kind : FFKind) (mapped : item.ff = some kind) :
    kind.itemLower ε x ∧ x ≤ kind.itemUpper ε β ∧ kind.observed stage ∧
      kind.keep ≤ FillUpStages.activeQuota stage kind.tableKind := by
  cases item <;> simp only [ItemKind.ff] at mapped <;> cases mapped
  all_goals
    simp_all [ItemKind.range, FFKind.itemLower, FFKind.itemUpper, FFKind.observed,
      FFKind.keep, FFKind.tableKind, FillUpStages.activeQuota]
  all_goals linarith

theorem ff_upper_bound {ε β : ℝ} (hε : Admissible ε) (kind : FFKind) :
    kind.itemUpper ε β ≤ 10 + 6 * ε := by
  cases kind <;> dsimp [FFKind.itemUpper]
  all_goals first | linarith [hε.1] | exact (min_le_right _ _).trans (by linarith [hε.1])

theorem Prepared.open_from_dispatch {m : ℕ} {ε initialΦ : ℝ} {initial ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    (classes : Classes m)
    (r : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources xs)
    (geometry : Geometry ε initial ignored unused classes) (hε : Admissible ε)
    (initialSubset : special ⊆ unused) (initialOrder : BinPool.Ordered (BinPool.initial unused special))
    (kind : FFKind) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ r.state.base.physical.packing.Φ)
    (range : (classify ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x).ff = some kind)
    (sizeBound : x ≤ 12)
    (missing : ffSearch initial (fun _ => 18 - 2 * ε) r.state kind x = none)
    (b : Fin m) (chosen : openFF classes r.state kind = .ffOpen kind b)
    (running : kind = .quarter → r.state.funding.finished = false)
    (available : kind = .quarter → r.state.funding.available.Nonempty) :
    ∃ r' : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources (x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing b x ∧
      ActionTrace initial (fun _ => 18 - 2 * ε) ignored ε r.state r.firstUse [x] [.ffOpen kind b] r'.state r'.firstUse := by
  have inv := (r.run.invariants hε).1.invariants.1
  have poolInv := inv.components.1.physical.components.2.1.invariants initialSubset initialOrder
  have subset := inv.from_initial.pool_steps.unused_subset
  have destination := openFF_destination classes r.state geometry hε subset poolInv.1 poolInv.2.1 kind b chosen
  have properties := ItemKind.ff_properties _ (classify_range _ _ _ x nonneg sizeBound) kind range
  have fresh : b ∈ fresh r.state.base.physical.pool := Finset.mem_sdiff.mpr ⟨destination.unused, destination.untouched⟩
  have selection : FFSelection (r.state.layout.methods.ff kind) (beta ε classes.betaInitial r.state.base.table.stage)
      (initial b) (ignored b) x :=
    ⟨properties.2.2.1.1, (beta_bounds hε geometry.betaBound _).2,
      geometry.initialBound b (subset destination.unused), geometry.countedBound b (subset destination.unused),
      geometry.ignoredNonneg b, destination.easy, destination.fourth,
      fun tracked => r.run.selected_capacity_order hε classes geometry r.ordered kind tracked properties.2.2.1 b fresh,
      fun same => by subst kind; exact r.parameters.2.2.2, properties.2.1⟩
  obtain ⟨plan, cap, credit, size, upper⟩ := selection.plan hε
  have room := r.run.ff_room hε kind b destination.untouched (r.parameters.1 kind).ge
  let j : Fin (r.state.layout.methods.ff kind).n := ⟨(r.state.layout.methods.ff kind).state.opened, room⟩
  obtain ⟨funding, funds⟩ : ∃ funding, OpeningFunding kind r.state.funding funding := by
    by_cases quarter : kind = .quarter
    · subst kind
      exact OpeningFunding.quarter_exists _ (running rfl) (available rfl)
    · exact ⟨r.state.funding, .ordinary kind quarter properties.2.2.1.1 r.state.funding⟩
  have empty : r.state.base.physical.packing.bins b = [] := by
    by_contra hn
    exact destination.untouched ((inv.components.1.physical.components.2.2 b).mpr hn)
  have fit : initial b + (r.state.base.physical.packing.bins b).sum + x ≤ 18 - 2 * ε := by
    rw [empty, List.sum_nil, add_zero]
    exact fresh_special_fits selection.levelBound (properties.2.1.trans (ff_upper_bound hε kind))
  obtain ⟨r', packed, _, trace⟩ := r.open_planned hε kind properties.2.2.1 plan upper j rfl x nonneg within size
    properties.1 b destination.unused destination.untouched (credit j rfl).le (cap j rfl) fit missing
    properties.2.2.2 destination.inside funding funds
    (fun same outside => destination.role same outside) destination.leftmost
  exact ⟨r', packed, trace⟩

end BinStretching.FillUpPolicy
