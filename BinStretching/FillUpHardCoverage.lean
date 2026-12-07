module

public import BinStretching.FillUpGroupedCoverage

/-! # The quota counter bounds actual bins beyond a surviving outside witness -/

@[expose] public section

namespace BinStretching.GroupSchedule

def State.outsideOpened (s : State) : ℕ := s.outside + if s.phase = .outside then 1 else 0

theorem Step.outsideOpened_mono {ρ : ℝ} {s t : State} (step : Step ρ s t) :
    s.outsideOpened ≤ t.outsideOpened := by cases step <;> simp [State.outsideOpened]

theorem Step.outsideOpened_increases {ρ : ℝ} {s t : State} (step : Step ρ s t)
    (outside : t.phase = .outside) : s.outsideOpened + 1 ≤ t.outsideOpened := by
  cases step <;> simp_all [State.outsideOpened]

end BinStretching.GroupSchedule

namespace BinStretching.RuleOne.Controller

open FillUpPolicy
attribute [local instance] Classical.propDecidable

def HardBeyond {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (barrier : Fin m)
    (s : State m ε ignored) : Prop :=
  ∀ kind, ((s.layout.hardOwned kind).filter (barrier < ·)).card ≤
    (s.layout.methods.hard kind).state.schedule.outsideOpened

theorem Operation.preserves_hard_beyond {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {barrier : Fin m} {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (before : HardBeyond barrier s) (ordered : BinPool.Ordered s.base.physical.pool)
    (witness : barrier ∈ outside s.base.physical.pool) : HardBeyond barrier t := by
  cases operation with
  | replan | ffPack | ffOpen | mixed | retained | immediate | promote | stageTwo | stageThree | stageFour | finishFunding => exact before
  | @hardPack other a =>
    intro kind
    change ((Function.update s.layout.hardOwned other (s.layout.hardOwned other) kind).filter (barrier < ·)).card ≤
      (Function.update s.layout.methods.hard other a.method kind).state.schedule.outsideOpened
    by_cases same : kind = other
    · subst kind; simpa only [Function.update_self, HardPacking.method, HardMethod.pack] using before other
    · simpa only [Function.update_of_ne same] using before kind
  | @hardStart other a =>
    intro kind
    change ((Function.update s.layout.hardOwned other (insert a.bin (s.layout.hardOwned other)) kind).filter (barrier < ·)).card ≤
      (Function.update s.layout.methods.hard other a.method kind).state.schedule.outsideOpened
    by_cases same : kind = other
    · subst kind
      simp only [Function.update_self]
      have earlier := special_before_outside _ ordered barrier witness a.bin (Finset.mem_sdiff.mpr ⟨a.special, a.untouched⟩)
      have excluded : ¬barrier < a.bin := not_lt_of_ge earlier.le
      simpa only [Finset.filter_insert, excluded, ite_false, HardStart.method, HardMethod.pack] using before other
    · simpa only [Function.update_of_ne same] using before kind
  | @hardAdvance other a pool batch =>
    intro kind
    change ((Function.update s.layout.hardOwned other (insert a.bin (s.layout.hardOwned other)) kind).filter (barrier < ·)).card ≤
      (Function.update s.layout.methods.hard other a.method kind).state.schedule.outsideOpened
    by_cases same : kind = other
    · subst kind
      simp only [Function.update_self]
      change ((insert a.bin (s.layout.hardOwned other)).filter (barrier < ·)).card ≤ a.next.outsideOpened
      by_cases later : barrier < a.bin
      · have phase : a.next.phase = .outside := by
          by_contra notOutside
          have special : a.next.phase = .special := by cases h : a.next.phase <;> simp_all
          have earlier := special_before_outside _ ordered barrier witness a.bin
            (Finset.mem_sdiff.mpr ⟨a.choice.mpr special, a.untouched⟩)
          exact (not_lt_of_ge earlier.le) later
        have count := before other
        have increase := a.order.outsideOpened_increases phase
        rw [Finset.filter_insert, ite_eq_left later]
        exact (Finset.card_insert_le _ _).trans (by omega)
      · rw [Finset.filter_insert, ite_eq_right later]
        exact (before other).trans a.order.outsideOpened_mono
    · simpa only [Function.update_of_ne same] using before kind

theorem MethodRun.hard_beyond {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (run : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε)
    (subset : special ⊆ unused) (ordered : BinPool.Ordered (BinPool.initial unused special))
    (barrier : Fin m) (witness : barrier ∈ outside s.base.physical.pool) : HardBeyond barrier s := by
  induction run with
  | initial layout empty =>
    intro kind
    have noBins : layout.hardOwned kind = ∅ := empty (.inr (.inl kind))
    change ((layout.hardOwned kind).filter (barrier < ·)).card ≤ _
    simp [noBins]
  | next previous operation ih =>
    have before := operation.pool_steps.outside_witness barrier witness
    have pool := (previous.invariants hε).1.invariants.1.components.1.physical.components.2.1
    exact operation.preserves_hard_beyond (ih before) (pool.invariants subset ordered).2.1 before

end BinStretching.RuleOne.Controller

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Result.hard_empty_count {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (nonempty : barrier ∉ classes.empty) (kind : HardKind) :
    (classes.empty ∩ result.final.prepared.state.layout.hardOwned kind).card ≤
      (result.final.prepared.state.layout.methods.hard kind).state.schedule.outside + 1 := by
  have run := result.final.prepared.run.toMethodRun
  have hard := run.hard_beyond result.assumptions.admissible result.assumptions.subset
    result.assumptions.ordered barrier witness kind
  have origin := (run.invariants result.assumptions.admissible).1.invariants.1.from_initial.pool_steps.unused_subset
  have barrierUnused := origin (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp witness).1).1
  have subset : classes.empty ∩ result.final.prepared.state.layout.hardOwned kind ⊆
      (result.final.prepared.state.layout.hardOwned kind).filter (barrier < ·) := by
    intro b member
    obtain ⟨empty, owned⟩ := Finset.mem_inter.mp member
    refine Finset.mem_filter.mpr ⟨owned, ?_⟩
    by_contra no
    exact nonempty (result.assumptions.geometry.emptySuffix b (result.assumptions.emptyInitial empty)
      empty barrier barrierUnused (le_of_not_gt no))
  have slots : (result.final.prepared.state.layout.methods.hard kind).state.schedule.outsideOpened ≤
      (result.final.prepared.state.layout.methods.hard kind).state.schedule.outside + 1 := by
    unfold GroupSchedule.State.outsideOpened
    split_ifs <;> omega
  exact (Finset.card_le_card subset).trans (hard.trans slots)

end BinStretching.FillUpPolicy
