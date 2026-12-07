module

public import BinStretching.RuleOneQuarterMinusRoles

/-! # The current quarter-minus role survives unrelated operations -/

@[expose] public section

namespace BinStretching.PhysicalPool

theorem Tracks.other_active_special {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    (tracked : Tracks table s) {kind other : FillUpStages.Kind} (different : kind ≠ other)
    {removed : Finset (Fin m)} (subset : removed ⊆ table.active kind)
    (b : Fin m) {pool : BinPool.State m} (batch : BinPool.RemovalBatch removed (BinPool.touch s.pool b) pool)
    (i : Fin m) (active : i ∈ table.active other) (special : i ∈ s.pool.special) : i ∈ pool.special := by
  rw [batch.summary.2.1]
  exact Finset.mem_sdiff.mpr ⟨special, fun hi =>
    Finset.disjoint_left.mp (tracked.separate different) (subset hi) active⟩

end BinStretching.PhysicalPool

namespace BinStretching.RuleOne.Controller

theorem QuarterMinusRoles.after_pool {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} (roles : QuarterMinusRoles s)
    (table : FillUpStages.State (Fin m)) (pool : BinPool.State m)
    (active : table.active .quarterMinus ⊆ s.base.table.active .quarterMinus)
    (special : ∀ i ∈ table.active .quarterMinus, i ∈ s.base.physical.pool.special → i ∈ pool.special) :
    QuarterMinusRoles (s.cleared table pool) := by
  intro i hi outside
  exact roles i (active hi) (fun hs => outside (special _ hi hs))

theorem QuarterMinusRoles.after_clear {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} (roles : QuarterMinusRoles s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    (kinds : Finset FillUpStages.Kind) (kept : FillUpStages.Kind.quarterMinus ∉ kinds)
    (table : FillUpStages.State (Fin m)) (active : table.active = FillUpStages.clearActive s.base.table.active kinds)
    {pool : BinPool.State m} (batch : BinPool.RemovalBatch (kinds.biUnion s.base.table.active) s.base.physical.pool pool) :
    QuarterMinusRoles (s.cleared table pool) := by
  have same : table.active .quarterMinus = s.base.table.active .quarterMinus := by
    rw [active]
    simp [FillUpStages.clearActive, kept]
  apply roles.after_pool table pool same.le
  intro i hi hs
  rw [same] at hi
  rw [batch.summary.2.1]
  refine Finset.mem_sdiff.mpr ⟨hs, ?_⟩
  intro removed
  obtain ⟨other, ho, hm⟩ := Finset.mem_biUnion.mp removed
  have different : other ≠ .quarterMinus := by intro he; subst other; exact kept ho
  exact Finset.disjoint_left.mp (tracked.separate different) hm hi

theorem QuarterMinusRoles.after_ffPacking {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (roles : QuarterMinusRoles s)
    (a : FFPacking initial capacity ignored s kind) : QuarterMinusRoles a.state := by
  cases kind <;> exact roles

theorem QuarterMinusRoles.after_mixed {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (roles : QuarterMinusRoles s)
    (a : MixedInsertion initial capacity ignored s kind) : QuarterMinusRoles a.state := by
  cases kind <;> exact roles

theorem QuarterMinusRoles.after_hardPacking {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (roles : QuarterMinusRoles s)
    (a : HardPacking initial capacity ignored s kind) : QuarterMinusRoles a.state := roles

theorem QuarterMinusRoles.after_retained {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (roles : QuarterMinusRoles s) (b : Fin m) (x : ℝ)
    (nonneg : 0 ≤ x) (within : x ≤ s.base.physical.packing.Φ)
    (fits : initial b + (s.base.physical.packing.bins b).sum + x ≤ capacity b) :
    QuarterMinusRoles (s.retained b x nonneg within fits) := roles

theorem QuarterMinusRoles.after_other_ffOpening {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : FFKind} (roles : QuarterMinusRoles s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    (a : FFOpening initial capacity ignored s kind) (different : kind ≠ .quarterMinus)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ a.binding.active)
      (BinPool.touch s.base.physical.pool a.bin) pool) : QuarterMinusRoles (a.state pool) := by
  have kinds : kind.tableKind ≠ .quarterMinus := by cases kind <;> simp_all [FFKind.tableKind]
  have same : (a.state pool).base.table.active .quarterMinus = s.base.table.active .quarterMinus := by
    simp [FFOpening.state, FillUpExecution.packed, Function.update_of_ne (Ne.symm kinds)]
  have next := roles.after_pool (a.state pool).base.table pool same.le (by
    intro i hi hs
    rw [same] at hi
    exact tracked.other_active_special kinds Finset.sdiff_subset a.bin batch i hi hs)
  cases kind <;> first | exact False.elim (different rfl) | exact next

theorem QuarterMinusRoles.after_hardAdvance {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (roles : QuarterMinusRoles s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    (a : HardAdvance initial capacity ignored s kind) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ {a.bin})
      (BinPool.touch s.base.physical.pool a.bin) pool) : QuarterMinusRoles (a.state pool) := by
  have kinds : kind.tableKind ≠ .quarterMinus := by cases kind <;> decide
  have same : (a.state pool).base.table.active .quarterMinus = s.base.table.active .quarterMinus := by
    simp [HardAdvance.state, FillUpExecution.packed, Function.update_of_ne (Ne.symm kinds)]
  exact roles.after_pool (a.state pool).base.table pool same.le (by
    intro i hi hs
    rw [same] at hi
    exact tracked.other_active_special kinds Finset.sdiff_subset a.bin batch i hi hs)

theorem QuarterMinusRoles.after_hardStart {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} {kind : HardKind} (roles : QuarterMinusRoles s)
    (a : HardStart initial capacity ignored s kind) : QuarterMinusRoles a.state := by
  have kinds : kind.tableKind ≠ .quarterMinus := by cases kind <;> decide
  intro i hi outside
  change (s.layout.ffBinding .quarterMinus).address i ∈
    Function.update s.base.table.active kind.tableKind {a.bin} .quarterMinus at hi
  rw [Function.update_of_ne (Ne.symm kinds)] at hi
  exact roles i hi outside

theorem QuarterMinusRoles.after_immediate {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (roles : QuarterMinusRoles s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    (a : ImmediateOpening initial capacity ignored s) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch {a.bin} (BinPool.touch s.base.physical.pool a.bin) pool) :
    QuarterMinusRoles (a.state pool) := by
  apply roles.after_pool s.base.table pool (Finset.Subset.refl _)
  intro i hi hs
  rw [batch.summary.2.1]
  refine Finset.mem_sdiff.mpr ⟨hs, ?_⟩
  intro removed
  have he := Finset.mem_singleton.mp removed
  subst i
  have ha : a.bin ∈ FillUpStages.activeBins s.base.table.active :=
    Finset.mem_biUnion.mpr ⟨.quarterMinus, Finset.mem_univ _, hi⟩
  rw [tracked.half] at ha
  exact a.untouched (Finset.mem_inter.mp ha).2

end BinStretching.RuleOne.Controller
