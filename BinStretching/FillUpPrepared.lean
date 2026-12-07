module

public import BinStretching.FillUpChosenProfiles
public import BinStretching.FillUpSearchExecution
public import BinStretching.FillUpHardStages
public import BinStretching.FillUpTrace

/-! # Physical executions with maintained online profile and order facts

The first-use history is the execution certificate. `Prepared.run` is derived
from it, so constructors maintain a single history. Profile, order and hard-bin
readiness remain explicit facts: the history alone does not assert them.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

structure Prepared {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε β₀ : ℝ)
    (unused special sources : Finset (Fin m)) (xs : List ℝ) where
  state : State m ε ignored
  parameters : Parameters β₀ state
  ordered : OrderedFF state
  hardReady : HardReady initial capacity β₀ state
  firstUse : List (Fin m)
  history : UseHistory initial capacity ignored initialΦ ε unused special sources xs state firstUse

/-- The first-use history already contains the physical execution. -/
theorem Prepared.run {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε β₀ : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs) :
    PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources xs r.state :=
  r.history.run

section

variable {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs items : List ℝ}

def Prepared.advance (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs)
    (hε : Admissible ε) {t : State m ε ignored} (op : Operation initial capacity ignored ε r.state items t)
    (physical : op.PhysicalChoices) (leftmost : op.LeftmostChoices) (profiles : op.ProfileChoices β₀) (hard : op.HardChoices β₀) :
    Prepared initial capacity ignored initialΦ ε β₀ unused special sources (items ++ xs) where
  state := t
  parameters := op.preserves_parameters β₀ hε r.parameters profiles
  ordered := op.preserves_order r.ordered leftmost
  hardReady := op.preserves_hard (r.run.invariants hε).1.invariants.1 hε r.hardReady hard
  firstUse := recordUse r.firstUse op.packedBin
  history := .next r.history op physical

def Prepared.replan (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs)
    (hε : Admissible ε) (kind : FFKind) (plan : (r.state.layout.methods.ff kind).Replan)
    (notLarge : kind ≠ .large)
    (upper : kind = .quarterMinus → ∀ i, quarterUpper ε (beta ε β₀ r.state.base.table.stage) ≤ plan.upper i) :
    Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs :=
  r.advance hε (Operation.replan r.state kind plan) trivial trivial ⟨notLarge, upper⟩ trivial

theorem Prepared.ff_open_exists
    (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs) (hε : Admissible ε)
    {kind : FFKind} (a : FFOpening initial capacity ignored r.state kind) (physical : a.CapacityChoice)
    (role : kind = .quarterMinus → a.bin ∉ r.state.base.physical.pool.special → a.j.val % 4 = 3)
    (leftmost : kind = .firstSmall ∨ kind = .quarter →
      ∀ b ∈ fresh r.state.base.physical.pool, a.bin ≤ b) :
    ∃ r' : Prepared initial capacity ignored initialΦ ε β₀ unused special sources (a.x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing a.bin a.x ∧
      r'.state.funding = a.funding ∧
      ActionTrace initial capacity ignored ε r.state r.firstUse [a.x] [FFKind.openAction kind a.bin] r'.state r'.firstUse := by
  have inv := (r.run.invariants hε).1.invariants.1.components.1
  obtain ⟨pool, _, _, _, batch⟩ := inv.tracked.open_exists inv.physical inv.table kind.tableKind
    a.bin a.x a.nonneg a.within a.physicalFits a.unused a.untouched a.binding.active
    a.active_properties.1 a.active_properties.2.1 (a.binding.active_card.trans a.enabled) a.inside
  exact ⟨r.advance hε (Operation.ffOpen a role pool batch) physical leftmost trivial trivial, rfl, rfl, (Operation.ffOpen a role pool batch).trace physical r.firstUse⟩

theorem Prepared.pack_from_search
    (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs) (hε : Admissible ε)
    (kind : FFKind) (observed : kind.observed r.state.base.table.stage)
    (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ r.state.base.physical.packing.Φ)
    (j : Fin (r.state.layout.methods.ff kind).state.opened)
    (found : ffSearch initial capacity r.state kind x = some j)
    (size : ∀ i : Fin (r.state.layout.methods.ff kind).n, i.val ≤ j.val → x ≤ (r.state.layout.methods.ff kind).upper i)
    (lower : kind.itemLower ε x) :
    ∃ r' : Prepared initial capacity ignored initialΦ ε β₀ unused special sources (x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing
        ((r.state.layout.ffBinding kind).address j) x ∧
      r'.state.base.table = r.state.base.table ∧ r'.state.funding = r.state.funding ∧
      ActionTrace initial capacity ignored ε r.state r.firstUse [x] [.ffPack kind j.val ((r.state.layout.ffBinding kind).address j)] r'.state r'.firstUse := by
  have choice := ffSearch_spec initial capacity r.state kind x j found
  let index : Fin (r.state.layout.methods.ff kind).n := ⟨j.val, j.isLt.trans_le (r.state.layout.methods.ff kind).run.shape.1⟩
  let a := FFPacking.from_physical (r.run.exact_bindings hε kind observed) index x j.isLt nonneg
    size lower within choice.1 (fun i hi => lt_of_not_ge (choice.2 i hi))
  exact ⟨r.advance hε (Operation.ffPack a) trivial trivial trivial trivial, rfl, rfl, rfl, (Operation.ffPack a).trace trivial r.firstUse⟩

end

theorem prepared_initial {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε β₀ : ℝ)
    (unused special sources : Finset (Fin m)) (hε : Admissible ε) (upper : β₀ ≤ 6 - 6 * ε)
    (initialOrder : InitialOrder unused := InitialOrder.fixed unused) :
    ∃ r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources [],
      r.state.base = FillUpExecution.initial unused special ignored initialΦ ∧
      r.state.funding = StageOneFunding.initial sources ∧
      r.state.layout.methods = initialMethods m hε β₀ upper ∧ r.firstUse = initialOrder.bins := by
  obtain ⟨s, run, base, funding, methods⟩ := initial_exists initial capacity ignored initialΦ ε β₀
    unused special sources hε upper
  have parameters : Parameters β₀ s := by
    unfold Parameters
    rw [methods, base]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro kind; cases kind <;> rfl
    · intro i; rfl
    · intro i; rfl
    · intro i
      exact min_le_right _ _
  have ordered : OrderedFF s := by
    intro kind tracked b member c fresh
    have empty : (s.layout.methods.ff kind).state.opened = 0 := by
      rw [methods]
      change (initialFF m hε kind).state.opened = 0
      rw [initialFF_empty]
      rfl
    obtain ⟨i, _, _⟩ := Finset.mem_map.mp member
    have := i.isLt
    omega
  have hard : HardReady initial capacity β₀ s := by
    intro kind
    constructor
    · rw [methods]; cases kind <;> rfl
    · by_cases dormant : kind = .largePlusAfter
      · subst kind
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [base]; exact ⟨rfl, Or.inl rfl⟩
        · unfold HardEmpty; rw [methods]; exact ⟨rfl, rfl⟩
      · refine Or.inr (Or.inr ⟨?_, Or.inl ⟨?_, ?_⟩⟩)
        · rw [base]; simp [hardLive, FillUpPolicy.dormant, retired, dormant, FillUpExecution.initial]
        · unfold HardEmpty; rw [methods]; cases kind <;> exact ⟨rfl, rfl⟩
        · rw [base]; rfl
  obtain ⟨order, history, same⟩ := run.use_history_from initialOrder
  exact ⟨⟨s, parameters, ordered, hard, order, history⟩, base, funding, methods, same rfl⟩

end BinStretching.FillUpPolicy
