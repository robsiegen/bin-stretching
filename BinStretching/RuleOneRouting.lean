module

public import BinStretching.RuleOneActiveFirstFit

/-!
# Routing a fitting item into an already removed physical bin

If the bin belongs to an observed First Fit trace, its physical removal
and the active-table invariant prove that it is a closed local bin. Its
trace records the insertion. Otherwise all observed traces can be retained.
The caller supplies only the physical bin, fit and remaining-input facts.
-/

@[expose] public section

namespace BinStretching.RuleOne

theorem FFKind.observed.current {kind : FFKind} {stage : FillUpStages.Stage}
    (observed : kind.observed stage) : kind.current stage := by
  intro same
  rcases same with quarter | large
  · exact observed.2 quarter
  · exact False.elim (observed.1 large)

namespace Controller

section

variable {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}

theorem PhysicalMethodRun.removed_ff_closed
    (h : PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε)
    (kind : FFKind) (observed : kind.observed s.base.table.stage) (b : Fin m)
    (owned : b ∈ (s.layout.ffBinding kind).owned) (removed : b ∉ s.base.physical.pool.unused) :
    b ∈ Finset.univ.map (s.layout.ffBinding kind).closureAddress := by
  by_contra notClosed
  have active : b ∈ (s.layout.ffBinding kind).active := Finset.mem_sdiff.mpr ⟨owned, notClosed⟩
  rw [← h.toMethodRun.active_bindings kind observed.current] at active
  have member : b ∈ FillUpStages.activeBins s.base.table.active :=
    Finset.mem_biUnion.mpr ⟨kind.tableKind, Finset.mem_univ _, active⟩
  rw [(h.invariants hε).1.invariants.1.components.1.tracked.half] at member
  exact removed (Finset.mem_inter.mp member).1

end

theorem PhysicalMethodRun.initial_exists {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε : ℝ)
    (unused special sources : Finset (Fin m)) (methods : Methods ε)
    (ff : ∀ kind, (methods.ff kind).state.opened = 0)
    (hard : ∀ kind, (methods.hard kind).items = []) (removed : ∀ kind, (methods.hard kind).removed = 0)
    (immediate : methods.immediate = []) :
    ∃ s : State m ε ignored,
      PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources [] s ∧
      s.base = FillUpExecution.initial unused special ignored initialΦ ∧
      s.funding = StageOneFunding.initial sources ∧ s.layout.methods = methods := by
  let layout := Layout.empty ignored (FillUpExecution.initial unused special ignored initialΦ).physical.packing
    methods ff hard removed immediate
  exact ⟨⟨FillUpExecution.initial unused special ignored initialΦ, StageOneFunding.initial sources, layout⟩,
    PhysicalMethodRun.initial layout (Layout.empty_owned _ _ _ _ _ _ _), rfl, rfl, rfl⟩

theorem PhysicalMethodRun.update_exists {m : ℕ} {initial capacity : Fin m → ℝ} {initialΦ ε : ℝ}
    {unused special : Finset (Fin m)} {xs : List ℝ} (credit : InitialCredit m) {s : State m ε credit.first}
    (h : PhysicalMethodRun initial capacity credit.first initialΦ ε unused special credit.sources xs s)
    (subset : special ⊆ unused) (ordered : BinPool.Ordered (BinPool.initial unused special))
    (initialSize : (special.card : ℝ) =
      (⌈(1 - (9 - ε) / (10 + 6 * ε)) * (unused.card : ℝ)⌉ : ℝ) + 20)
    (hΦ : 0 ≤ initialΦ) (hε : Admissible ε) {δ : ℝ} (hδ : δ ≤ 4)
    (budget : initialΦ + ∑ i, credit.ignored i ≤ ((unused.card : ℝ) - 100 + δ) * (9 - ε)) :
    ∃ pool, BinPool.PromotionBatch s.requested s.base.physical.pool pool ∧
      PhysicalMethodRun initial capacity credit.first initialΦ ε unused special credit.sources xs (s.promoted pool) ∧
      BinPool.Ordered pool ∧ ⌊(s.promoted pool).score⌋ ≤ (pool.promotions : ℤ) ∧
      15 < pool.special.card ∧ pool.special.card + 57 < pool.unused.card ∧
      8 ≤ (pool.special \ pool.touched).card ∧ 50 ≤ (BinPool.candidates pool).card := by
  obtain ⟨pool, batch, _, order, hd, hu, inside, outside⟩ :=
    (h.invariants hε).1.accounted_update credit subset ordered initialSize hΦ hε hδ budget
  exact ⟨pool, batch, PhysicalMethodRun.next h (Operation.promote s pool batch) trivial,
    order, s.promoted_updated batch, hd, hu, inside, outside⟩

end Controller
end BinStretching.RuleOne
