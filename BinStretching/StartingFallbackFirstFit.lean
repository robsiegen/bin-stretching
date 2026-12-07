module

public import BinStretching.StartingFallbackThreats

/-! # First Fit completes the input from a good fallback state -/

@[expose] public section

namespace BinStretching.Starting.Fallback

open scoped BigOperators

theorem Core.firstFitFor_continuation {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (support : Supported ε past s) (future : List ℝ)
    (feasible : ListFeasible m (past ++ future)) (α : ℝ) (positive : 0 < α)
    (heavyBins : Finset (Fin m)) (heavy : ∀ b ∈ heavyBins, 12 ≤ s.raw.assigned b)
    (average : (12 + α) * (heavyBins.card : ℝ) ≤ ∑ b ∈ heavyBins, s.raw.assigned b)
    (threshold : (3 + ε) / (3 + ε + α) * (m : ℝ) + 4 ≤ heavyBins.card) :
    ∃ final,
      FirstFitRun (fun i => 18 - 2 * ε - firstFitInitial ε s.raw i) (fun _ => []) future final := by
  have ready := core.ledger
  have assigned : (∑ b, s.raw.assigned b) = past.sum := core.ledger.assigned_sum
  have prefixVolume := assigned.symm.trans (firstFitFor_volume hε heavyBins heavy)
  have top := core.top_threat_assigned hε support feasible.prefix
  rw [← firstFitInitial_low_complement hε] at top
  obtain ⟨final, run, _, _⟩ := firstFit_case hε α positive m heavyBins.card
    (firstFitFor_count hε heavyBins heavy) (∑ b ∈ heavyBins, s.raw.assigned b) average
    (firstFitOtherFor ε s.raw heavyBins)
    (fun i => (Finset.mem_filter.mp (subsetIndex_mem s.raw.assigned _ i)).2.2)
    (core.firstFitFor_exceptions hε heavyBins) threshold
    (firstFitInitial ε s.raw) (fun i => (ready.firstFitInitial_bounds i).1)
    (fun i => (ready.firstFitInitial_bounds i).2) (firstFitInitial_decreasing ε s.raw)
    past future feasible prefixVolume top
  exact ⟨final, run⟩


theorem Core.firstFitGood_frozen {m : ℕ} {ε : ℝ} {past future : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (support : Supported ε past s)
    (feasible : ListFeasible m (past ++ future)) (good : FirstFitGood ε s.raw) :
    ∃ added final,
      FirstFitRun (fun i => 18 - 2 * ε - firstFitInitial ε s.raw i) (fun _ => []) future added ∧
      PackingRun (fun _ => 18 - 2 * ε) s.raw.physical future final ∧
      (∀ b, s.raw.tag b = .frozen → final b = s.raw.physical b) := by
  obtain ⟨heavyBins, threshold, heavy⟩ := good
  have average : (12 + (1 - 3 * ε)) * (heavyBins.card : ℝ) ≤ ∑ b ∈ heavyBins, s.raw.assigned b := by
    have bound := Finset.sum_le_sum (s := heavyBins) (fun b member => heavy b member)
    simp only [Finset.sum_const, nsmul_eq_mul] at bound
    nlinarith
  obtain ⟨added, run⟩ := core.firstFitFor_continuation hε support future feasible (1 - 3 * ε)
    (by linarith [hε.2]) heavyBins (fun b member => by have bound := heavy b member; linarith [hε.2])
    average (by convert threshold using 1; ring)
  have active : ∀ i, s.raw.tag (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i) ≠ .frozen := by
    intro i frozen
    have lower := core.ledger.frozen _ frozen
    have bound := (core.ledger.firstFitInitial_bounds i).2
    change s.raw.assigned (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i) ≤ 8 - 8 * ε at bound
    linarith [hε.1]
  have upper : ∀ i, (s.raw.physical (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i)).sum ≤
      firstFitInitial ε s.raw i + ((fun _ => []) i : List ℝ).sum := by
    intro i
    simpa only [List.sum_nil, add_zero, firstFitInitial] using core.ledger.account.2.2 _ (active i)
  obtain ⟨final, physical, _, fixed⟩ := FirstFitRun.physical_untouched _ (subsetIndex_injective _ _)
    (firstFitInitial ε s.raw) run s.raw.physical upper
  refine ⟨added, final, run, physical, ?_⟩
  intro b frozen
  apply fixed b
  intro i same
  exact active i (same.symm ▸ frozen)

end BinStretching.Starting.Fallback
