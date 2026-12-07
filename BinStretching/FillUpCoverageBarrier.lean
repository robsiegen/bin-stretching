module

public import BinStretching.FillUpGroupBudgets

/-! # A surviving untouched outside bin constrains all earlier selections -/

@[expose] public section

namespace BinStretching.BinPool

theorem Step.special_persists_untouched {m : ℕ} {s t : State m} (step : Step s t)
    (b : Fin m) (special : b ∈ s.special) (untouched : b ∉ t.touched) : b ∈ t.special := by
  cases step with
  | touch | removeOutside => exact special
  | promote => exact Finset.mem_insert_of_mem special
  | removeSpecial c unused inside touched =>
    exact Finset.mem_erase.mpr ⟨fun same => untouched (same ▸ touched), special⟩

theorem Steps.special_persists_untouched {m : ℕ} {s t : State m} (steps : Steps s t)
    (b : Fin m) (special : b ∈ s.special) (untouched : b ∉ t.touched) : b ∈ t.special := by
  induction steps with
  | refl => exact special
  | next previous step ih =>
    exact step.special_persists_untouched b (ih (fun member => untouched (step.touched_mono member))) untouched

theorem Steps.outside_witness {m : ℕ} {s t : State m} (steps : Steps s t)
    (b : Fin m) (outside : b ∈ FillUpPolicy.outside t) : b ∈ FillUpPolicy.outside s := by
  obtain ⟨⟨unused, untouched⟩, notSpecial⟩ := Finset.mem_sdiff.mp outside |>.imp_left Finset.mem_sdiff.mp
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨steps.unused_subset unused,
    fun member => untouched (steps.touched_mono member)⟩,
    fun member => notSpecial (steps.special_persists_untouched b member untouched)⟩

end BinStretching.BinPool

namespace BinStretching.RuleOne.Controller

theorem ActionTrace.pool_steps {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {first last : List (Fin m)} {items : List ℝ} {events : List (FillUpPolicy.Action m)}
    (trace : ActionTrace initial capacity ignored ε s first items events t last) :
    BinPool.Steps s.base.physical.pool t.base.physical.pool := by
  induction trace with
  | refl => exact .refl _
  | next previous op physical ih => exact ih.trans op.pool_steps

end BinStretching.RuleOne.Controller

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem special_before_outside {m : ℕ} (pool : BinPool.State m) (ordered : BinPool.Ordered pool)
    (b : Fin m) (witness : b ∈ outside pool) (a : Fin m) (chosen : a ∈ special pool) : a < b := by
  obtain ⟨fresh, outside⟩ := Finset.mem_sdiff.mp witness
  obtain ⟨unused, untouched⟩ := Finset.mem_sdiff.mp fresh
  obtain ⟨inside, new⟩ := Finset.mem_sdiff.mp chosen
  by_contra later
  have order : b ≤ a := le_of_not_gt later
  rcases lt_or_eq_of_le order with before | rfl
  · exact outside (ordered b unused untouched a inside new before)
  · exact outside inside

theorem Classes.chooseEasy_le_witness {m : ℕ} (classes : Classes m) (pool : BinPool.State m)
    (ordered : BinPool.Ordered pool) (b : Fin m) (witness : b ∈ outside pool)
    (notPair : b ∉ classes.pairs) (nonempty : b ∉ classes.empty)
    (a : Fin m) (chosen : classes.chooseEasy pool = some a) : a ≤ b := by
  have eligible : b ∈ classes.easyOutside pool :=
    Finset.mem_sdiff.mpr ⟨witness, fun member => (Finset.mem_union.mp member).elim notPair nonempty⟩
  rcases (classes.chooseEasy_spec pool a).mp chosen with inside | ⟨_, ordinary | ⟨none, _, _⟩⟩
  · exact (special_before_outside pool ordered b witness a (Finset.mem_sdiff.mp inside.1).1).le
  · exact ordinary.2 b eligible
  · exact False.elim (by rw [none] at eligible; exact Finset.notMem_empty _ eligible)



theorem AlgorithmStep.pool_steps {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (step : AlgorithmStep initial credit initialΦ ε unused special classes r input t rest) :
    BinPool.Steps r.prepared.state.base.physical.pool t.prepared.state.base.physical.pool := by
  cases step with
  | pack r x tail available action b selected bin packed insertion trace next update =>
    exact trace.pool_steps.trans update.2.2.2.pool_steps
  | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
    exact trace.pool_steps.trans update.2.2.2.pool_steps
  | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
    exact trace.pool_steps.trans update.2.2.2.pool_steps

theorem AlgorithmRun.pool_steps {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest) :
    BinPool.Steps r.prepared.state.base.physical.pool t.prepared.state.base.physical.pool := by
  induction run with
  | refl => exact .refl _
  | step first later ih => exact first.pool_steps.trans ih


end BinStretching.FillUpPolicy
