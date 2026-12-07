module

public import BinStretching.TrackedBins
public import BinStretching.PoolProtection
public import BinStretching.PromotionCounter

/-!
# Outside-removal intervals with physically tracked active bins

The five half-full exceptions are derived from the active table. The
removal count and volume accounting are derived from physical execution.
Only ordinary completed-bin loads and the identified forced set remain
as hypotheses for the interval estimate.
-/

@[expose] public section

namespace BinStretching.PhysicalPool

theorem Tracks.outside_score_drop {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {unused special : Finset (Fin m)} {xs : List ℝ}
    {s t : State m} {table : FillUpStages.State (Fin m)}
    (tracked : Tracks table s) (tableRun : FillUpStages.Reachable table)
    (run : Run initial capacity ignored initialΦ unused special xs s)
    (steps : Steps initial capacity s t) (hi : ∀ i, 0 ≤ ignored i)
    {ε : ℝ} (hε : Admissible ε) (forced : Finset (Fin m)) (hf : forced.card ≤ 1)
    (hfull : ∀ i ∈ t.pool.closedOutside \ s.pool.closedOutside, i ∉ forced →
      10 + 6 * ε ≤ (t.packing.bins i).sum) :
    s.packing.V / (10 + 6 * ε) - (s.pool.removedOutside : ℝ) - 6 ≤
      t.packing.V / (10 + 6 * ε) - (t.pool.removedOutside : ℝ) := by
  apply steps.outside_score_drop run hi hε (halfFull s \ s.pool.special) forced
    (tracked.outside_half_bound tableRun) hf ?_ hfull
  intro i hir hhalf
  exact Finset.mem_sdiff.mpr ⟨hhalf,
    steps.pool_steps.outside_not_special run.components.2.1 (Finset.mem_sdiff.mp hir).1⟩

/-- When the endpoint table records all forced outside exceptions, its
stage invariant also supplies the bound of one forced outside removal. -/
theorem Tracks.outside_score_drop_with_stage {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {unused special : Finset (Fin m)} {xs : List ℝ}
    {s t : State m} {before after : FillUpStages.State (Fin m)}
    (tracked : Tracks before s) (beforeRun : FillUpStages.Reachable before)
    (afterRun : FillUpStages.Reachable after)
    (run : Run initial capacity ignored initialΦ unused special xs s)
    (steps : Steps initial capacity s t) (hi : ∀ i, 0 ≤ ignored i)
    {ε : ℝ} (hε : Admissible ε)
    (hfull : ∀ i ∈ t.pool.closedOutside \ s.pool.closedOutside, i ∉ after.forcedOutside →
      10 + 6 * ε ≤ (t.packing.bins i).sum) :
    s.packing.V / (10 + 6 * ε) - (s.pool.removedOutside : ℝ) - 6 ≤
      t.packing.V / (10 + 6 * ε) - (t.pool.removedOutside : ℝ) :=
  tracked.outside_score_drop beforeRun run steps hi hε after.forcedOutside
    afterRun.stage_exceptions.2 hfull

/-- A separate funding account may add credit without inserting items.
Its monotone growth preserves the same six-unit interval loss. This is
the interface needed to combine the physical and Stage-1 credit accounts. -/
theorem Tracks.outside_score_drop_with_extra {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {unused special : Finset (Fin m)} {xs : List ℝ}
    {s t : State m} {before after : FillUpStages.State (Fin m)}
    (tracked : Tracks before s) (beforeRun : FillUpStages.Reachable before)
    (afterRun : FillUpStages.Reachable after)
    (run : Run initial capacity ignored initialΦ unused special xs s)
    (steps : Steps initial capacity s t) (hi : ∀ i, 0 ≤ ignored i)
    {ε : ℝ} (hε : Admissible ε)
    (hfull : ∀ i ∈ t.pool.closedOutside \ s.pool.closedOutside, i ∉ after.forcedOutside →
      10 + 6 * ε ≤ (t.packing.bins i).sum)
    (extraBefore extraAfter : ℝ) (extraMono : extraBefore ≤ extraAfter) :
    (s.packing.V + extraBefore) / (10 + 6 * ε) - (s.pool.removedOutside : ℝ) - 6 ≤
      (t.packing.V + extraAfter) / (10 + 6 * ε) - (t.pool.removedOutside : ℝ) := by
  have physical := tracked.outside_score_drop_with_stage beforeRun afterRun run steps hi hε hfull
  have positive : 0 < 10 + 6 * ε := by linarith [hε.1]
  have extra := (div_le_div_iff_of_pos_right positive).mpr extraMono
  simp only [add_div]
  linarith

end BinStretching.PhysicalPool
