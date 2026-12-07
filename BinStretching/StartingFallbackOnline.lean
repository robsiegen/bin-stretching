module

public import BinStretching.FirstFitOnlineContinuation
public import BinStretching.StartingFallbackCompletion

/-! # The prescribed-or-Best-Fit fallback has a single causal continuation -/

@[expose] public section

namespace BinStretching.Starting.Fallback

open OnlinePacking

theorem Certificate.canContinue {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (certificate : Certificate ε past s) (hε : Admissible ε) (positive : 0 < m) :
    CanContinue (18 - 2 * ε) past s.raw.physical := by
  apply canContinue_of_progress (fun state : State m => state.raw.physical) s
    (fun observed state => Certificate ε (past ++ observed) state)
    (by simpa only [List.append_nil] using certificate)
  intro observed state x valid feasible
  by_cases good : FirstFitGood ε state.raw
  · exact Or.inr (valid.core.firstFitGood_canContinue hε valid.supported good)
  · left
    have currentFeasible : ListFeasible m ((past ++ observed) ++ [x]) := by
      simpa only [List.append_assoc] using feasible
    obtain ⟨next, step⟩ := valid.core.advance_exists hε positive valid.supported valid.reserve currentFeasible
    have nonneg := (feasible.item_bounds x (by simp)).1
    exact ⟨next, by simpa only [List.append_assoc] using valid.advance hε nonneg good step,
      advance_physical_run valid.core.ledger.account nonneg step⟩

end BinStretching.Starting.Fallback
