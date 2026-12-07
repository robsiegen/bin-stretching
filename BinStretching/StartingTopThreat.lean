module

public import BinStretching.StartingSourceExclusion

/-! # Unconditional top-item threat bounds for the actual starting phase

The swap rule proves pair/source exclusion. All three weight threats
therefore have bounds derived from the actual run.
-/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

theorem Result.top_threat_levels {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (level : Fin m → ℝ)
    (upper : ∀ b, result.final.tag b ≠ .frozen → level b ≤ (result.final.virtual b).sum) :
    weightThreat m (topWeight ε) result.consumed ≤
      m - (Finset.univ.filter (fun b => 6 - 2 * ε < level b)).card :=
  result.top_threat_levels_of_pair_source_exclusion hε feasible
    (fun pairs => result.no_source_with_quarters hε (Or.inr pairs)) level upper

theorem Result.top_threat_assigned {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input) :
    weightThreat m (topWeight ε) result.consumed ≤
      m - (Finset.univ.filter (fun b => 6 - 2 * ε < result.final.assigned b)).card :=
  result.top_threat_levels hε feasible _ result.history.state.ready.upper


end BinStretching.Starting
