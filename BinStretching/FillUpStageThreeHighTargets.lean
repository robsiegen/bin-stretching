module

public import BinStretching.FillUpStageThreeTargets
public import BinStretching.StartingHighBetaOrder

/-! # Stage 3B has consumed every usable initially low bin beyond the witness -/

@[expose] public section

namespace BinStretching.Starting

open FillUpPolicy RuleOne RuleOne.Controller
attribute [local instance] Classical.propDecidable

theorem liveUsableLow_marked_of_highBeta {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε s).betaInitial) :
    liveUsableLow ε s ⊆ (liveClasses ε s).marked := by
  intro b low
  obtain ⟨kind, level⟩ := (mem_liveUsableLow _ _ _).mp low
  rw [mem_liveClasses_marked]
  apply lowLevel_marked_of_highBeta ready hε highBeta
  rw [mem_pullBins, mem_lowLevelBins]
  refine ⟨?_, level⟩
  change (s.tag (liveAddress ε s b)).regular = true
  cases tag : s.tag (liveAddress ε s b) <;> simp_all [Tag.lowStart, Tag.regular]

theorem Result.fillUp_stageThreeB_low_targets {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (three : fill.final.prepared.state.base.table.stage = .three)
    (highBeta : (9 - ε) / 2 < (fillUpClasses ε result.final).betaInitial)
    (barrier : Fin (liveBins ε result.final).card)
    (witness : barrier ∈ outside fill.final.prepared.state.base.physical.pool)
    (kind : barrier ∈ (liveClasses ε result.final).lowKinds) :
    (∀ b ∈ liveUsableLow ε result.final, barrier < b) ∧
      liveUsableLow ε result.final ⊆ fill.final.prepared.state.base.physical.pool.touched := by
  have threshold : betaTwo ε (liveClasses ε result.final).betaInitial = (9 - ε) / 2 := by
    rw [liveClasses_betaInitial, betaTwo, min_eq_right highBeta.le, max_eq_right (by linarith [hε.1])]
  have high : (9 - ε) / 2 < (liveClasses ε result.final).accounting barrier := by
    by_contra no
    have low : barrier ∈ liveUsableLow ε result.final := Finset.mem_filter.mpr ⟨kind, le_of_not_gt no⟩
    have marked := liveUsableLow_marked_of_highBeta result.history.state.ready hε highBeta low
    obtain ⟨⟨unused, untouched⟩, notSpecial⟩ := Finset.mem_sdiff.mp witness |>.imp_left Finset.mem_sdiff.mp
    have member : barrier ∈ (liveClasses ε result.final).low ε .two fill.final.prepared.state.base.physical.pool :=
      ((liveClasses ε result.final).low_spec _ _ _ _).mpr
        ⟨unused, untouched, notSpecial, kind, by simpa only [beta, threshold] using le_of_not_gt no, Or.inl marked⟩
    rw [fill.stageThree_low_empty three] at member
    exact Finset.notMem_empty _ member
  have beyond := result.liveUsableLow_beyond hε barrier kind high
  refine ⟨beyond, fill.stageThree_marked_target_touched three barrier witness _ beyond
    (liveUsableLow_initial _ _) (Finset.filter_subset _ _)
    (liveUsableLow_marked_of_highBeta result.history.state.ready hε highBeta) ?_⟩
  intro b member
  rw [threshold]
  exact (Finset.mem_filter.mp member).2

end BinStretching.Starting
