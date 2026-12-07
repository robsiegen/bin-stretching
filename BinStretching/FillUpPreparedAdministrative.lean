module

public import BinStretching.FillUpPrepared

/-! # Source completion, stage changes and promotion updates with maintained profiles -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

section

variable {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ}

theorem Prepared.finish_stage_one
    (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs) (hε : Admissible ε)
    (stage : r.state.base.table.stage = .one) (running : r.state.funding.finished = false)
    (short : r.state.funding.available.card < 3) :
    ∃ r' : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs,
      r'.state.base.table.stage = .two ∧ r'.state.base.physical.packing = r.state.base.physical.packing ∧
      r'.state.funding = StageOneFunding.finish r.state.funding ∧
      r'.state.funding.available = ∅ ∧ r'.state.funding.spent = sources ∧
      ActionTrace initial capacity ignored ε r.state r.firstUse [] [.finishFunding, .stageTwo] r'.state r'.firstUse := by
  let funded := r.advance hε (Operation.finishFunding (initial := initial) (capacity := capacity) r.state running short) trivial trivial trivial trivial
  have inv := (funded.run.invariants hε).1.invariants.1.components.1
  obtain ⟨pool, _, _, _, batch, _⟩ := inv.tracked.stage_two_exists inv.physical inv.table stage
  let next := funded.advance hε (Operation.stageTwo (initial := initial) (capacity := capacity) funded.state stage pool batch) trivial trivial trivial trivial
  refine ⟨next, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · have credit := (funded.run.invariants hε).1.invariants.1.components.2.components.2
    exact (credit.all_assigned rfl).2
  · exact ((Operation.finishFunding (initial := initial) (capacity := capacity) r.state running short).trace trivial r.firstUse).trans
      ((Operation.stageTwo (initial := initial) (capacity := capacity) funded.state stage pool batch).trace trivial funded.firstUse)

theorem Prepared.stage_three
    (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs) (hε : Admissible ε)
    (stage : r.state.base.table.stage = .two) :
    ∃ r' : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs,
      r'.state.base.table.stage = .three ∧ r'.state.base.physical.packing = r.state.base.physical.packing ∧
      r'.state.funding = r.state.funding ∧
      r'.state.base.table.active .largePlus = ∅ ∧
      r'.state.base.table.active .largeMinus = r.state.base.table.active .largeMinus ∧
      r'.state.base.table.active .quarterMinus = r.state.base.table.active .quarterMinus ∧
      ActionTrace initial capacity ignored ε r.state r.firstUse [] [.stageThree] r'.state r'.firstUse := by
  have inv := (r.run.invariants hε).1.invariants.1.components.1
  obtain ⟨pool, _, _, _, batch, _⟩ := inv.tracked.stage_three_exists inv.physical inv.table stage
  exact ⟨r.advance hε (Operation.stageThree (initial := initial) (capacity := capacity) r.state stage pool batch) trivial trivial trivial trivial,
    rfl, rfl, rfl, rfl, rfl, rfl, (Operation.stageThree (initial := initial) (capacity := capacity) r.state stage pool batch).trace trivial r.firstUse⟩

theorem Prepared.stage_four
    (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs) (hε : Admissible ε)
    (stage : r.state.base.table.stage = .three) :
    ∃ r' : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs,
      r'.state.base.table.stage = .four ∧ r'.state.base.physical = r.state.base.physical ∧
      r'.state.funding = r.state.funding ∧ r'.state.base.table.active = r.state.base.table.active ∧
      ActionTrace initial capacity ignored ε r.state r.firstUse [] [.stageFour] r'.state r'.firstUse := by
  exact ⟨r.advance hε (Operation.stageFour (initial := initial) (capacity := capacity) r.state stage) trivial trivial trivial trivial, rfl, rfl, rfl, rfl, (Operation.stageFour (initial := initial) (capacity := capacity) r.state stage).trace trivial r.firstUse⟩

theorem Prepared.removed_from_search
    (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs) (hε : Admissible ε)
    (firstUse : List (Fin m)) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ r.state.base.physical.packing.Φ)
    (b : Fin m) (found : removedSearch initial capacity r.state.base.physical firstUse x = some b) :
    ∃ r' : Prepared initial capacity ignored initialΦ ε β₀ unused special sources (x :: xs),
      r'.state.base.physical.packing = CreditedPacking.put r.state.base.physical.packing b x ∧
      r'.state.base.table = r.state.base.table ∧ r'.state.funding = r.state.funding ∧
      ActionTrace initial capacity ignored ε r.state r.firstUse [x] [.removed b] r'.state r'.firstUse := by
  classical
  have selected := removedSearch_spec initial capacity r.state.base.physical firstUse x b found
  have fits := selected.2.1
  have removed := selected.1
  by_cases owner : ∃ kind, kind.observed r.state.base.table.stage ∧ b ∈ (r.state.layout.ffBinding kind).owned
  · obtain ⟨kind, observed, owned⟩ := owner
    obtain ⟨index, _, address⟩ := Finset.mem_map.mp (r.run.removed_ff_closed hε kind observed b owned removed)
    let j : Fin (r.state.layout.methods.ff kind).n :=
      ⟨index.val, index.isLt.trans_le ((Nat.sub_le _ _).trans (r.state.layout.methods.ff kind).run.shape.1)⟩
    have closed : j.val + kind.keep < (r.state.layout.methods.ff kind).state.opened := by
      have hi := index.isLt
      dsimp [j]
      omega
    have physical : (r.state.layout.ffBinding kind).address ⟨j.val, by omega⟩ = b := address
    let a := MixedInsertion.from_physical (r.run.exact_bindings hε kind observed) j closed x nonneg within
      (by rw [physical]; exact fits) (by rw [physical]; exact removed)
    refine ⟨r.advance hε (Operation.mixed a) trivial trivial trivial trivial, ?_, rfl, rfl, ?_⟩
    · change CreditedPacking.put r.state.base.physical.packing a.bin x = _
      exact congrArg (fun bin => CreditedPacking.put r.state.base.physical.packing bin x) physical
    · have trace := (Operation.mixed a).trace trivial r.firstUse
      change ActionTrace initial capacity ignored ε r.state r.firstUse [x] [.removed a.bin] _ _ at trace
      have eq : a.bin = b := physical
      simpa only [Prepared.advance, Operation.packedBin, eq] using trace
  · let operation := Operation.retained r.state b x nonneg within fits removed
    have choices : operation.PhysicalChoices := by
      intro kind observed member
      exact owner ⟨kind, observed, member⟩
    exact ⟨r.advance hε operation choices trivial trivial trivial, rfl, rfl, rfl, operation.trace choices r.firstUse⟩

end

theorem Prepared.update {m : ℕ} {initial capacity : Fin m → ℝ} {initialΦ ε β₀ : ℝ}
    {unused special : Finset (Fin m)} {xs : List ℝ} (credit : InitialCredit m)
    (r : Prepared initial capacity credit.first initialΦ ε β₀ unused special credit.sources xs)
    (subset : special ⊆ unused) (ordered : BinPool.Ordered (BinPool.initial unused special))
    (initialSize : (special.card : ℝ) =
      (⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉ : ℝ) + 20)
    (hΦ : 0 ≤ initialΦ) (hε : Admissible ε) {δ : ℝ} (hδ : δ ≤ 4)
    (budget : initialΦ + ∑ i, credit.ignored i ≤ ((unused.card : ℝ) - 100 + δ) * (9 - ε)) :
    ∃ r' : Prepared initial capacity credit.first initialΦ ε β₀ unused special credit.sources xs,
      r'.state.base.physical.packing = r.state.base.physical.packing ∧
      r'.state.base.table = r.state.base.table ∧ r'.state.funding = r.state.funding ∧
      BinPool.Ordered r'.state.base.physical.pool ∧
      ⌊r'.state.score⌋ ≤ (r'.state.base.physical.pool.promotions : ℤ) ∧
      8 ≤ (FillUpPolicy.special r'.state.base.physical.pool).card ∧
      50 ≤ (outside r'.state.base.physical.pool).card ∧
      ActionTrace initial capacity credit.first ε r.state r.firstUse [] [.update] r'.state r'.firstUse := by
  obtain ⟨pool, batch, _, order, floor, _, _, inside, outsideCount⟩ :=
    r.run.update_exists credit subset ordered initialSize hΦ hε hδ budget
  let next := r.advance hε (Operation.promote (initial := initial) (capacity := capacity) r.state pool batch) trivial trivial trivial trivial
  refine ⟨next, rfl, rfl, rfl, order, floor, inside, ?_, (Operation.promote (initial := initial) (capacity := capacity) r.state pool batch).trace trivial r.firstUse⟩
  have equality : outside pool = BinPool.candidates pool := by
    ext b
    simp only [outside, fresh, BinPool.candidates, Finset.mem_sdiff]
    tauto
  change 50 ≤ (outside pool).card
  simpa only [equality] using outsideCount

end BinStretching.FillUpPolicy
