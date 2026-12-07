module

public import BinStretching.RuleOneQuotaBindings
public import BinStretching.RuleOneStageOneLarge

/-! # Closure certificates and stage changes for explicit operation results -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

section

variable {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}

theorem FFOpening.certified_from_roles {kind : FFKind} (a : FFOpening initial capacity ignored s kind)
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (hε : Admissible ε) (roles : QuarterMinusRoles s) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ a.binding.active)
      (BinPool.touch s.base.physical.pool a.bin) pool) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources (a.x :: xs) (a.state pool) := by
  apply a.certified_step_from_items h hε _ pool batch
  intro i active outside
  cases kind with
  | easy => trivial
  | quarterMinus => exact a.quarterMinus_conditions roles i active outside
  | firstSmall | secondSmall | quarter | large =>
    exact False.elim (outside (h.invariants.1.components.1.tracked.inside _ (by decide) active))

theorem FFOpening.preserves_roles {kind : FFKind} (a : FFOpening initial capacity ignored s kind)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical) (roles : QuarterMinusRoles s)
    (choice : kind = .quarterMinus → a.bin ∉ s.base.physical.pool.special → a.j.val % 4 = 3)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ a.binding.active)
      (BinPool.touch s.base.physical.pool a.bin) pool) : QuarterMinusRoles (a.state pool) := by
  by_cases same : kind = .quarterMinus
  · subst kind
    exact a.quarterMinus_roles (choice rfl) pool batch
  · exact roles.after_other_ffOpening tracked a same pool batch

theorem HardAdvance.certified_step {kind : HardKind} (a : HardAdvance initial capacity ignored s kind)
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ {a.bin})
      (BinPool.touch s.base.physical.pool a.bin) pool) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources (a.x :: xs) (a.state pool) := by
  refine CertifiedRun.next h (a.step pool batch) ?_
  intro i hi hn
  change i ∈ pool.closedOutside \ s.base.physical.pool.closedOutside at hi
  rw [batch.outside] at hi
  have hm := Finset.mem_sdiff.mp hi
  rcases Finset.mem_union.mp hm.1 with old | new
  · exact False.elim (hm.2 old)
  · have hc := Finset.mem_sdiff.mp new
    have he : i = a.current := by
      have member := (Finset.mem_sdiff.mp hc.1).1
      rw [a.binding.active] at member
      exact Finset.mem_singleton.mp member
    subst i
    have phase : (s.layout.methods.hard kind).state.schedule.phase = .outside := by
      cases hp : (s.layout.methods.hard kind).state.schedule.phase with
      | special => exact False.elim (hc.2 (a.binding.phase.mpr hp))
      | outside => rfl
    have cert := (s.layout.methods.hard kind).certificate phase a.full
    rw [← a.binding.contents] at cert
    exact cert.mono ((a.step pool batch).physical.physical_steps.packing_steps.contents_sublist a.current)

theorem ImmediateOpening.certified_step (a : ImmediateOpening initial capacity ignored s)
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch {a.bin} (BinPool.touch s.base.physical.pool a.bin) pool) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources (a.x :: xs) (a.state pool) := by
  refine CertifiedRun.next h (a.step pool batch) ?_
  intro i hi hn
  change i ∈ pool.closedOutside \ s.base.physical.pool.closedOutside at hi
  rw [batch.outside] at hi
  have hm := Finset.mem_sdiff.mp hi
  rcases Finset.mem_union.mp hm.1 with old | new
  · exact False.elim (hm.2 old)
  · have hc := Finset.mem_sdiff.mp new
    have he := Finset.mem_singleton.mp hc.1
    subst i
    exact OutsideCertificate.top a.x
      (by simp [ImmediateOpening.state, FillUpExecution.packed, CreditedPacking.put]) (a.top hc.2)

theorem CertifiedRun.stage_two_batch
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (stage : s.base.table.stage = .one) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active .quarter ∪ s.base.table.active .large)
      s.base.physical.pool pool) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources xs
      (s.cleared (FillUpStages.toTwo s.base.table) pool) := by
  have he : ({FillUpStages.Kind.quarter, .large} : Finset FillUpStages.Kind).biUnion s.base.table.active =
      s.base.table.active .quarter ∪ s.base.table.active .large := by ext i; simp
  apply h.clear _ {.quarter, .large} (FillUpStages.toTwo_step s.base.table stage) rfl pool (he ▸ batch)
  · rw [he]
    exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right
  · intro i hi
    rw [batch.outside] at hi
    have hm := Finset.mem_sdiff.mp hi
    rcases Finset.mem_union.mp hm.1 with old | new
    · exact False.elim (hm.2 old)
    · have hc := Finset.mem_sdiff.mp new
      rcases Finset.mem_union.mp hc.1 with quarter | large
      · exact False.elim (hc.2 (h.invariants.1.components.1.tracked.inside .quarter (by decide) quarter))
      · exact False.elim (hc.2 (h.invariants.1.components.1.tracked.inside .large (by decide) large))

theorem CertifiedRun.stage_three_batch
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (stage : s.base.table.stage = .two) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active .largePlus) s.base.physical.pool pool) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources xs
      (s.cleared (FillUpStages.toThree s.base.table s.base.physical.pool.special) pool) := by
  have he : ({FillUpStages.Kind.largePlus} : Finset FillUpStages.Kind).biUnion s.base.table.active =
      s.base.table.active .largePlus := by ext i; simp
  apply h.clear _ {.largePlus} (FillUpStages.toThree_step s.base.table s.base.physical.pool.special stage)
    rfl pool (he ▸ batch)
  · rw [he]
    exact Finset.subset_union_right
  · intro i hi
    rw [batch.outside] at hi
    have hm := Finset.mem_sdiff.mp hi
    rcases Finset.mem_union.mp hm.1 with old | new
    · exact False.elim (hm.2 old)
    · exact Finset.mem_union_right _ new

end
end BinStretching.RuleOne.Controller
