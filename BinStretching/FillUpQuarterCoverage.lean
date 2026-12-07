module

public import BinStretching.FillUpHardCoverage

/-! # Every quarter-minus bin beyond the witness has its three preceding partners -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open FillUpPolicy
attribute [local instance] Classical.propDecidable

def QuarterBeyond {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (barrier : Fin m)
    (s : State m ε ignored) : Prop :=
  ∀ i : Fin (s.layout.methods.ff .quarterMinus).state.opened,
    barrier < (s.layout.ffBinding .quarterMinus).address i → i.val % 4 = 3

theorem Operation.preserves_quarter_beyond {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {barrier : Fin m} {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (before : QuarterBeyond barrier s) (ordered : BinPool.Ordered s.base.physical.pool)
    (witness : barrier ∈ outside s.base.physical.pool) : QuarterBeyond barrier t := by
  cases operation with
  | replan other plan => cases other <;> exact before
  | ffPack a => rename_i other; cases other <;> exact before
  | mixed a => rename_i other; cases other <;> exact before
  | retained | hardPack | hardStart | hardAdvance | immediate | promote | stageTwo | stageThree | stageFour | finishFunding => exact before
  | ffOpen a choice pool batch =>
    rename_i other
    cases other
    all_goals try exact before
    intro i later
    change barrier < a.binding.address i at later
    have bound : i.val < (s.layout.methods.ff .quarterMinus).state.opened + 1 := i.isLt
    by_cases old : i.val < (s.layout.methods.ff .quarterMinus).state.opened
    · have eq : i = Fin.castSucc ⟨i.val, old⟩ := Fin.ext rfl
      have address : a.binding.address i = (s.layout.ffBinding .quarterMinus).address ⟨i.val, old⟩ := by
        exact (congrArg a.binding.address eq).trans (appendAddress_castSucc (s.layout.ffBinding .quarterMinus).address a.bin (a.fresh (.inl .quarterMinus)) ⟨i.val, old⟩)
      exact before ⟨i.val, old⟩ (address ▸ later)
    · have value : i.val = (s.layout.methods.ff .quarterMinus).state.opened := by omega
      have eq : i = Fin.last (s.layout.methods.ff .quarterMinus).state.opened := Fin.ext value
      have address : a.binding.address i = a.bin := by rw [eq]; exact appendAddress_last (s.layout.ffBinding .quarterMinus).address a.bin (a.fresh (.inl .quarterMinus))
      have notSpecial : a.bin ∉ s.base.physical.pool.special := by
        intro inside
        have earlier := special_before_outside _ ordered barrier witness a.bin (Finset.mem_sdiff.mpr ⟨inside, a.untouched⟩)
        exact (not_lt_of_ge earlier.le) (address ▸ later)
      have role := choice rfl notSpecial
      change i.val % 4 = 3
      rw [value, ← a.next]
      exact role

theorem MethodRun.quarter_beyond {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (run : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε)
    (subset : special ⊆ unused) (ordered : BinPool.Ordered (BinPool.initial unused special))
    (barrier : Fin m) (witness : barrier ∈ outside s.base.physical.pool) : QuarterBeyond barrier s := by
  induction run with
  | initial layout empty =>
    have opened : (layout.methods.ff .quarterMinus).state.opened = 0 := by
      have cards := congrArg Finset.card (empty (.inl .quarterMinus))
      simpa [Layout.owned, FFBinding.owned] using cards
    intro i _
    have bound : i.val < (layout.methods.ff .quarterMinus).state.opened := i.isLt
    omega
  | next previous operation ih =>
    have before := operation.pool_steps.outside_witness barrier witness
    have pool := (previous.invariants hε).1.invariants.1.components.1.physical.components.2.1
    exact operation.preserves_quarter_beyond (ih before) (pool.invariants subset ordered).2.1 before

theorem quarter_positions_card (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => i.val % 4 = 3)).card ≤ n / 4 := by
  have injection := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin n)).filter (fun i => i.val % 4 = 3))
    (t := Finset.range (n / 4)) (fun i => i.val / 4) (by
      intro i member
      have role := (Finset.mem_filter.mp member).2
      have bound := i.isLt
      apply Finset.mem_range.mpr
      change i.val / 4 < n / 4
      omega) (by
      intro i hi j hj same
      have first := (Finset.mem_filter.mp hi).2
      have second := (Finset.mem_filter.mp hj).2
      change i.val / 4 = j.val / 4 at same
      apply Fin.ext
      omega)
  simpa only [Finset.card_range] using injection

end BinStretching.RuleOne.Controller

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem Result.quarter_empty_count {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (nonempty : barrier ∉ classes.empty) :
    (classes.empty ∩ result.final.prepared.state.layout.owned (.inl .quarterMinus)).card ≤
      (result.final.prepared.state.layout.methods.ff .quarterMinus).state.opened / 4 := by
  classical
  let s := result.final.prepared.state
  let indices := (Finset.univ : Finset (Fin (s.layout.methods.ff .quarterMinus).state.opened)).filter (fun i => i.val % 4 = 3)
  have run := result.final.prepared.run.toMethodRun
  have quarter := run.quarter_beyond result.assumptions.admissible result.assumptions.subset
    result.assumptions.ordered barrier witness
  have origin := (run.invariants result.assumptions.admissible).1.invariants.1.from_initial.pool_steps.unused_subset
  have barrierUnused := origin (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp witness).1).1
  have subset : classes.empty ∩ s.layout.owned (.inl .quarterMinus) ⊆ indices.map (s.layout.ffBinding .quarterMinus).address := by
    intro b member
    obtain ⟨empty, owned⟩ := Finset.mem_inter.mp member
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp owned
    refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    apply quarter i
    by_contra no
    exact nonempty (result.assumptions.geometry.emptySuffix _ (result.assumptions.emptyInitial empty)
      empty barrier barrierUnused (le_of_not_gt no))
  have bound := Finset.card_le_card subset
  rw [Finset.card_map] at bound
  exact bound.trans (quarter_positions_card _)

end BinStretching.FillUpPolicy
