module

public import BinStretching.FillUpAlgorithm
public import BinStretching.FillUpMarking

/-! # Public fill-up construction and its guarantees

The initial special set is constructed from the budget. The dispatcher
then runs to input completion or the first exhaustion configuration,
preserving Rules 1--3, capacity, input order and the physical credit account.
Excluding exhaustion using the final counting argument is a separate theorem.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

structure Guarantees {m : ℕ} (initial : Fin m → ℝ) (credit : InitialCredit m) (ε : ℝ)
    (xs : List ℝ) (s : State m ε credit.first) : Prop where
  capacity : ∀ b, initial b + (s.base.physical.packing.bins b).sum ≤ 18 - 2 * ε
  ruleOne : (9 - ε) * ((s.base.physical.pool.removedSpecial : ℝ) +
    (s.base.physical.pool.removedOutside : ℝ) - 4) ≤ s.volume
  ruleTwo : (10 + 6 * ε) * ((s.base.physical.pool.removedOutside : ℝ) +
    (s.base.physical.pool.promotions : ℝ) - 6) ≤ s.volume
  halfFull : (PhysicalPool.halfFull s.base.physical).card ≤ 8
  creditBound : s.volume ≤ xs.sum + ∑ b, credit.ignored b
  updated : ⌊s.score⌋ ≤ (s.base.physical.pool.promotions : ℤ)
  specialReserve : 8 ≤ (special s.base.physical.pool).card
  outsideReserve : 50 ≤ (outside s.base.physical.pool).card

theorem Runtime.guarantees {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m} {xs : List ℝ}
    (r : Runtime initial credit initialΦ ε unused special classes xs)
    (hε : Admissible ε) (capacity : ∀ b, initial b ≤ 18 - 2 * ε) :
    Guarantees initial credit ε xs r.prepared.state := by
  have certified := (r.prepared.run.invariants hε).1
  have rules := certified.accounted_rules credit hε
  exact ⟨certified.invariants.1.components.1.physical.components.1.capacity capacity,
    rules.1, rules.2.1, rules.2.2.1, rules.2.2.2,
    r.settled.2.1, r.settled.2.2.1, r.settled.2.2.2⟩

structure Result {m : ℕ} (initial : Fin m → ℝ) (credit : InitialCredit m)
    (initialΦ ε : ℝ) (unused : Finset (Fin m)) (classes : Classes m) (input : List ℝ)
    (initialOrder : InitialOrder unused) where
  special : Finset (Fin m)
  assumptions : Assumptions initial credit initialΦ ε unused special classes
  before : Prepared initial (fun _ => 18 - 2 * ε) credit.first initialΦ ε classes.betaInitial unused special credit.sources []
  start : Runtime initial credit initialΦ ε unused special classes []
  consumed : List ℝ
  final : Runtime initial credit initialΦ ε unused special classes consumed
  remaining : List ℝ
  initialBase : before.state.base = FillUpExecution.initial unused special credit.first initialΦ
  initialMethods : before.state.layout.methods = FillUpPolicy.initialMethods m assumptions.admissible
    classes.betaInitial assumptions.geometry.betaBound
  initialFirstUse : before.firstUse = initialOrder.bins
  initialUpdate : Updated before start.prepared
  execution : AlgorithmRun initial credit initialΦ ε unused special classes start input final remaining
  terminal : remaining = [] ∨ Exhausted classes final.prepared.state
  stageComplete : ¬(final.prepared.state.base.table.stage = .one ∧ final.prepared.state.funding.available = ∅)

theorem result_exists {m : ℕ} (initial : Fin m → ℝ) (credit : InitialCredit m) (initialΦ ε : ℝ)
    (unused : Finset (Fin m)) (classes : Classes m) (input : List ℝ)
    (hε : Admissible ε) (geometry : Geometry ε initial credit.first unused classes)
    (capacity : ∀ b, initial b ≤ 18 - 2 * ε) (emptyInitial : classes.empty ⊆ unused)
    (hΦ : 0 ≤ initialΦ)
    (budget : initialΦ + ∑ b, credit.ignored b ≤ ((unused.card : ℝ) - 100 + 4) * (9 - ε))
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) (volume : input.sum ≤ initialΦ)
    (initialOrder : InitialOrder unused := InitialOrder.fixed unused) :
    Nonempty (Result initial credit initialΦ ε unused classes input initialOrder) := by
  obtain ⟨special, subset, initialSize, ordered, _⟩ := FillUpExecution.initialization_exists unused credit.ignored
    initialΦ credit.nonneg hΦ hε (δ := 4) le_rfl budget
  let assumptions : Assumptions initial credit initialΦ ε unused special classes :=
    ⟨hε, geometry, capacity, emptyInitial, subset, ordered, initialSize, hΦ, budget⟩
  obtain ⟨before, start, base, methods, update, firstUse⟩ := initialized assumptions initialOrder
  have remaining : start.prepared.state.base.physical.packing.Φ = initialΦ := by
    rw [update.1, base]
    rfl
  obtain ⟨consumed, final, rest, run, terminal, normalized⟩ := finish_from assumptions start input sizes
    (by rw [remaining]; exact volume)
  exact ⟨⟨special, assumptions, before, start, consumed, final, rest, base, methods, firstUse, update, run, terminal, normalized⟩⟩

/-- The proof-carrying mathematical algorithm. Real comparisons and finite
choices are noncomputable; every returned operation has a kernel-checked
physical realization and the specified promotion update. -/
noncomputable def fillUp {m : ℕ} (initial : Fin m → ℝ) (credit : InitialCredit m) (initialΦ ε : ℝ)
    (unused : Finset (Fin m)) (classes : Classes m) (input : List ℝ)
    (hε : Admissible ε) (geometry : Geometry ε initial credit.first unused classes)
    (capacity : ∀ b, initial b ≤ 18 - 2 * ε) (emptyInitial : classes.empty ⊆ unused)
    (hΦ : 0 ≤ initialΦ)
    (budget : initialΦ + ∑ b, credit.ignored b ≤ ((unused.card : ℝ) - 100 + 4) * (9 - ε))
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 12) (volume : input.sum ≤ initialΦ)
    (initialOrder : InitialOrder unused := InitialOrder.fixed unused) :
    Result initial credit initialΦ ε unused classes input initialOrder :=
  Classical.choice (result_exists initial credit initialΦ ε unused classes input hε geometry capacity emptyInitial hΦ budget sizes volume initialOrder)

theorem Result.input_conserved {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder) :
    input = result.consumed.reverse ++ result.remaining := by
  simpa only [List.reverse_nil, List.nil_append] using result.execution.input_conserved

theorem Result.guarantees {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder) :
    Guarantees initial credit ε result.consumed result.final.prepared.state :=
  result.final.guarantees result.assumptions.admissible result.assumptions.capacity

theorem Result.exhausted_if_unpacked {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder) (unpacked : result.remaining ≠ []) :
    Exhausted classes result.final.prepared.state := result.terminal.resolve_left unpacked

end BinStretching.FillUpPolicy
