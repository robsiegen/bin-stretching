module

public import BinStretching.MainOnlineTheorem
public import BinStretching.OnlineStrategyExecution

/-! # Operational form of the normalized main theorem -/

@[expose] public section

namespace BinStretching.OnlinePacking

/-- Physical form of the main theorem, using the SAME fixed online strategy.

The first two conjuncts give the load guarantee and preservation of earlier
item assignments under extension. For every feasible input, `PackingRun`
starts with empty bins and inserts every item exactly once; the permutation
statement retains multiplicities, and every physical bin obeys the bound.

The final conjunct starts a further insertion trace from the EXACT bins
already obtained on `past`. Thus a future suffix cannot justify moving or
repacking earlier items. The offline feasibility condition concerns the
combined input `past ++ future`; no future sizes are observations supplied
to the strategy. All statements concern finite inputs or finite prefixes. -/
theorem manuscript_main_physical {ε : ℝ}
    (lower : (1 : ℝ) / 33 ≤ ε) (upper : ε < 2 * Real.sqrt (19 / 3 : ℝ) - 5) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ strategy : Strategy m,
      strategy.UnitCorrect (3 / 2 - ε / 6) ∧ PrefixConsistent strategy.assignment ∧
      (∀ xs, UnitFeasible m xs →
        Starting.PackingRun (fun _ => 3 / 2 - ε / 6) (fun _ => []) xs (strategy.physicalBins xs) ∧
        (Starting.items (strategy.physicalBins xs)).Perm xs ∧
        (∀ b, (strategy.physicalBins xs b).sum ≤ 3 / 2 - ε / 6) ∧
        (∀ b x, x ∈ strategy.physicalBins xs b → 0 < x)) ∧
      (∀ past future, UnitFeasible m (past ++ future) →
        Starting.PackingRun (fun _ => 3 / 2 - ε / 6) (strategy.physicalBins past) future
          (strategy.physicalBins (past ++ future))) := by
  obtain ⟨N, strategies⟩ := manuscript_main lower upper
  refine ⟨N, ?_⟩
  intro m large
  obtain ⟨strategy, correct⟩ := strategies m large
  change strategy.UnitCorrect (3 / 2 - ε / 6) at correct
  exact ⟨strategy, correct, strategy.assignment_prefix_consistent,
    fun xs feasible => ⟨correct.physical_execution xs feasible, correct.physical_guarantees xs feasible⟩,
    correct.physical_continuation⟩

theorem rational_endpoint_physical {m : ℕ} (large : 64000064 ≤ m) :
    ∃ strategy : Strategy m, strategy.UnitCorrect (148 / 99) ∧
      ∀ xs, UnitFeasible m xs →
        Starting.PackingRun (fun _ => (148 / 99 : ℝ)) (fun _ => []) xs (strategy.physicalBins xs) ∧
        (Starting.items (strategy.physicalBins xs)).Perm xs ∧
        (∀ b, (strategy.physicalBins xs b).sum ≤ 148 / 99) ∧
        (∀ b x, x ∈ strategy.physicalBins xs b → 0 < x) := by
  obtain ⟨strategy, correct⟩ := ratio_148_over_99 large
  exact ⟨strategy, correct, fun xs feasible =>
    ⟨correct.physical_execution xs feasible, correct.physical_guarantees xs feasible⟩⟩

end BinStretching.OnlinePacking
