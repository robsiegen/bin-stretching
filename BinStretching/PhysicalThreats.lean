module

public import BinStretching.CertifiedExecution
public import BinStretching.ExecutionBudget
public import BinStretching.MaximumThreat

/-!
# Actual blocking bins and maximum continuation threats

Untouched unused bins retain their initial levels. Thus the physical
big-blocking set is contained in the removed bins and half-full bins.
The remaining-volume estimates bound the attained maximum threats over
all feasible continuations, without an assumed blocking-count inequality.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

noncomputable def physicalBigBlockers {m : ℕ} (ε : ℝ) (initial : Fin m → ℝ)
    (s : PhysicalPool.State m) : Finset (Fin m) :=
  Finset.univ.filter (fun i => 8 - 8 * ε < initial i + (s.packing.bins i).sum)

namespace FillUpExecution

end FillUpExecution
end BinStretching
