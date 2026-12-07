module

public import BinStretching.FillUpDispatchProgress
public import BinStretching.FillUpStageProgress

/-! # Settled fill-up states and their initial assumptions

The starting phase supplies the class geometry and remaining-volume
budget. The fill-up phase derives its live reserves by performing Rule 3.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

structure Assumptions {m : ℕ} (initial : Fin m → ℝ) (credit : InitialCredit m)
    (initialΦ ε : ℝ) (unused special : Finset (Fin m)) (classes : Classes m) : Prop where
  admissible : Admissible ε
  geometry : Geometry ε initial credit.first unused classes
  capacity : ∀ b, initial b ≤ 18 - 2 * ε
  emptyInitial : classes.empty ⊆ unused
  subset : special ⊆ unused
  ordered : BinPool.Ordered (BinPool.initial unused special)
  initialSize : (special.card : ℝ) =
    (⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉ : ℝ) + 20
  nonnegVolume : 0 ≤ initialΦ
  budget : initialΦ + ∑ i, credit.ignored i ≤ ((unused.card : ℝ) - 100 + 4) * (9 - ε)

def Settled {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : Prop :=
  BinPool.Ordered s.base.physical.pool ∧
    ⌊s.score⌋ ≤ (s.base.physical.pool.promotions : ℤ) ∧
    8 ≤ (special s.base.physical.pool).card ∧ 50 ≤ (outside s.base.physical.pool).card

structure Runtime {m : ℕ} (initial : Fin m → ℝ) (credit : InitialCredit m) (initialΦ ε : ℝ)
    (unused special : Finset (Fin m)) (classes : Classes m) (xs : List ℝ) where
  prepared : Prepared initial (fun _ => 18 - 2 * ε) credit.first initialΦ ε classes.betaInitial unused special credit.sources xs
  settled : Settled prepared.state

def Updated {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    (before after : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs) : Prop :=
  after.state.base.physical.packing = before.state.base.physical.packing ∧
    after.state.base.table = before.state.base.table ∧ after.state.funding = before.state.funding ∧
    ActionTrace initial capacity ignored ε before.state before.firstUse [] [.update] after.state after.firstUse

def Exhausted {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (classes : Classes m) (s : State m ε ignored) : Prop :=
  classes.empty ⊆ s.base.physical.pool.touched

section

variable {m : ℕ} {ε initialΦ : ℝ} {initial : Fin m → ℝ} {credit : InitialCredit m}
  {unused special : Finset (Fin m)} {classes : Classes m} {xs : List ℝ}

theorem Assumptions.settle (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    (r : Prepared initial (fun _ => 18 - 2 * ε) credit.first initialΦ ε classes.betaInitial unused special credit.sources xs) :
    ∃ next : Runtime initial credit initialΦ ε unused special classes xs, Updated r next.prepared := by
  obtain ⟨next, packing, table, funding, order, floor, inside, outside, trace⟩ :=
    r.update credit assumptions.subset assumptions.ordered assumptions.initialSize assumptions.nonnegVolume
      assumptions.admissible (δ := 4) le_rfl assumptions.budget
  exact ⟨⟨next, order, floor, inside, outside⟩, packing, table, funding, trace⟩

theorem Runtime.empty_reserve (r : Runtime initial credit initialΦ ε unused special classes xs)
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    (remaining : ¬Exhausted classes r.prepared.state) :
    (classes.emptyOutside r.prepared.state.base.physical.pool).Nonempty := by
  classical
  have inv := (r.prepared.run.invariants assumptions.admissible).1.invariants.1
  apply assumptions.geometry.empty_outside r.prepared.state.base.physical.pool inv.from_initial.pool_steps.unused_subset
    r.settled.1 (Finset.card_pos.mp (by have := r.settled.2.2.2; omega))
  have missing := remaining
  simp only [Exhausted, Finset.subset_iff, not_forall] at missing
  obtain ⟨b, empty, untouched⟩ := missing
  have unusedNow := inv.from_initial.pool_steps.untouched_unused b (assumptions.emptyInitial empty) untouched
  exact ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨unusedNow, untouched⟩, empty⟩⟩

theorem Runtime.progress (r : Runtime initial credit initialΦ ε unused special classes xs)
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    (remaining : ¬Exhausted classes r.prepared.state)
    (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ r.prepared.state.base.physical.packing.Φ) (sizeBound : x ≤ 12) :
    Progress r.prepared x (dispatch initial (fun _ => 18 - 2 * ε) classes r.prepared.state r.prepared.firstUse x) :=
  r.prepared.dispatch_progress classes assumptions.geometry assumptions.admissible assumptions.subset assumptions.ordered
    (Finset.card_pos.mp (by have := r.settled.2.2.1; omega)) (r.empty_reserve assumptions remaining) x nonneg within sizeBound

theorem initialized (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    (initialOrder : InitialOrder unused := InitialOrder.fixed unused) :
    ∃ (before : Prepared initial (fun _ => 18 - 2 * ε) credit.first initialΦ ε classes.betaInitial unused special credit.sources [])
      (r : Runtime initial credit initialΦ ε unused special classes []),
      before.state.base = FillUpExecution.initial unused special credit.first initialΦ ∧
      before.state.layout.methods = initialMethods m assumptions.admissible classes.betaInitial assumptions.geometry.betaBound ∧
      Updated before r.prepared ∧ before.firstUse = initialOrder.bins := by
  obtain ⟨before, base, _, methods, firstUse⟩ := prepared_initial initial (fun _ => 18 - 2 * ε) credit.first initialΦ ε
    classes.betaInitial unused special credit.sources assumptions.admissible assumptions.geometry.betaBound initialOrder
  obtain ⟨next, update⟩ := assumptions.settle before
  exact ⟨before, next, base, methods, update, firstUse⟩

end
end BinStretching.FillUpPolicy
