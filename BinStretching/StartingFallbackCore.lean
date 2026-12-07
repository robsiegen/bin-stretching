module

public import BinStretching.StartingFallbackInvariant

/-! # A preserved certificate for continuation after empty bins are exhausted -/

@[expose] public section

namespace BinStretching.Starting.Fallback

theorem advance_exceptional_counts {m : ℕ} {ε x : ℝ} {s t : State m}
    (occupied : Occupied s) (noLow : NoLow s) (step : advance ε s x = some t) :
    count t.raw.tag Tag.half ≤ count s.raw.tag Tag.half ∧
      tagCount t.raw.tag .large ≤ tagCount s.raw.tag .large ∧
      tagCount t.raw.tag .niceOne ≤ tagCount s.raw.tag .niceOne := by
  refine ⟨?_, ?_, ?_⟩
  · apply count_mono
    intro b half
    exact (advance_exceptional_origin occupied noLow step b).1 half
  · apply count_mono
    intro b large
    simpa only [beq_iff_eq] using (advance_exceptional_origin occupied noLow step b).2.1 (by simpa using large)
  · apply count_mono
    intro b nice
    simpa only [beq_iff_eq] using (advance_exceptional_origin occupied noLow step b).2.2 (by simpa using nice)

structure Core {m : ℕ} (ε : ℝ) (past : List ℝ) (s : State m) : Prop where
  ledger : Ledger ε past s
  classified : Classified ε s
  noLow : NoLow s
  otherWeight : OtherWeight ε s
  charged : ChargedVolumeInvariant ε s.raw
  dense : DenseComplete ε s.raw
  middle : MiddleInvariant s.raw.tag

theorem Core.ofResult {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) (hε : Admissible ε)
    (empty : ¬∃ b, result.final.tag b = .empty) (low : count result.final.tag Tag.lowStart = 0)
    (pairs : tagCount result.final.tag .quarterTwo = 0) (dense : DenseComplete ε result.final) :
    Core ε result.consumed (ofStarting result.final) := by
  refine ⟨Ledger.ofResult result empty, fun b _ => result.history.state.ready.contents b,
    ?_, ?_, result.charged_volume hε, dense, result.history.state.middle⟩
  · intro b
    have none := (count_zero result.final.tag Tag.lowStart).mp low b
    have noPair := (tagCount_zero_iff result.final.tag .quarterTwo).mp pairs b
    change result.final.tag b ≠ .small ∧ result.final.tag b ≠ .quarterOne ∧ result.final.tag b ≠ .quarterTwo
    exact ⟨fun tag => by simp [tag, Tag.lowStart] at none,
      fun tag => by simp [tag, Tag.lowStart] at none, noPair⟩
  · intro b impossible; simp [ofStarting] at impossible

theorem Core.advance {m : ℕ} {ε x : ℝ} {past : List ℝ} {s t : State m}
    (before : Core ε past s) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (notFirstFit : ¬FirstFitGood ε s.raw) (step : advance ε s x = some t) : Core ε (past ++ [x]) t := by
  have counts := advance_exceptional_counts before.ledger.occupied before.noLow step
  refine ⟨before.ledger.advance nonneg step,
    advance_classified hε nonneg before.ledger.occupied before.classified step,
    advance_noLow before.ledger.occupied before.noLow step, ?_,
    advance_charged before.ledger.occupied before.charged nonneg step, ?_,
    counts.1.trans before.middle.1, counts.2.1.trans before.middle.2⟩
  · rcases advance_cases step with ⟨choice, found, rfl⟩ | ⟨failed, b, _, rfl⟩
    · exact prescribed_otherWeight before.ledger.occupied before.otherWeight found
    · exact fallback_otherWeight before.otherWeight
        (bin_two hε before.ledger.occupied before.classified before.noLow before.otherWeight)
        (dispatch_none_positive hε before.ledger.occupied before.ledger.frozen before.dense notFirstFit failed).2 b
  · have bound : (count s.raw.tag Tag.completeBin : ℝ) ≤ count t.raw.tag Tag.completeBin := by
      exact_mod_cast advance_complete_count before.ledger.occupied step
    exact before.dense.trans bound

theorem Core.known {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (b : Fin m) (nonempty : s.raw.tag b ≠ .empty) : Contents ε (s.raw.tag b) (s.raw.virtual b) :=
  core.classified b (fun other => nonempty ((core.ledger.occupied b).mp other))

theorem Core.bin_two {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (b : Fin m) : 2 ≤ ((s.raw.virtual b).map (bigWeight ε)).sum :=
  Fallback.bin_two hε core.ledger.occupied core.classified core.noLow core.otherWeight b

theorem Core.bin_four {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (b : Fin m)
    (notHalf : (s.raw.tag b).half = false) (notLarge : s.raw.tag b ≠ .large) (notNice : s.raw.tag b ≠ .niceOne) :
    4 ≤ ((s.raw.virtual b).map (bigWeight ε)).sum := by
  by_cases other : b ∈ s.other
  · exact core.otherWeight b other
  · have content := (core.classified b other).big_units hε
    have nonempty : s.raw.tag b ≠ .empty := fun empty => other ((core.ledger.occupied b).mpr empty)
    have low := core.noLow b
    cases tag : s.raw.tag b <;> simp_all [Tag.bigUnits, Tag.half]
    omega

end BinStretching.Starting.Fallback
