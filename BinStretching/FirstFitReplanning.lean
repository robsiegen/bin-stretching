module

public import BinStretching.RuleOneMethods

/-! # Choosing unused trace parameters when their physical bins are selected

Only opened positions constrain a recorded execution. The remaining
capacities, upper bounds and credits can be changed without replaying or
changing any item. This makes the trace compatible with online selection.
-/

@[expose] public section

namespace BinStretching.OrderedFirstFit

theorem Run.replan {n keep : ℕ} {capacity upper nextCapacity nextUpper : Fin n → ℝ}
    {s : State n} (run : Run keep capacity upper s)
    (hc : ∀ i, i.val < s.opened → nextCapacity i = capacity i)
    (hu : ∀ i, i.val < s.opened → nextUpper i = upper i) :
    Run keep nextCapacity nextUpper s := by
  induction run with
  | empty => exact Run.empty
  | @pack s previous j x opened nonneg size fits first ih =>
    apply Run.pack (ih hc hu) j x opened nonneg
    · intro i hi
      rw [hu i (lt_of_le_of_lt hi opened)]
      exact size i hi
    · simpa only [hc j opened] using fits
    · intro i hi
      simpa only [hc i (lt_trans hi opened)] using first i hi
  | @openBin s previous j x next nonneg size fits first ih =>
    have oldC : ∀ i, i.val < s.opened → nextCapacity i = capacity i :=
      fun i hi => hc i (by change i.val < s.opened + 1; omega)
    have oldU : ∀ i, i.val < s.opened → nextUpper i = upper i :=
      fun i hi => hu i (by change i.val < s.opened + 1; omega)
    apply Run.openBin (ih oldC oldU) j x next nonneg
    · intro i hi
      rw [hu i (by change i.val < s.opened + 1; change i.val ≤ j.val at hi; omega)]
      exact size i hi
    · simpa only [hc j (by change j.val < s.opened + 1; omega)] using fits
    · intro i hi
      simpa only [oldC i (lt_of_lt_of_eq hi next)] using first i hi
  | @extra s previous j x closed nonneg fits ih =>
    apply Run.extra (ih hc hu) j x closed nonneg
    simpa only [hc j (by change j.val < s.opened; omega)] using fits

end BinStretching.OrderedFirstFit

namespace BinStretching.RuleOne

structure FFMethod.Replan {ε : ℝ} {kind : FFKind} (a : FFMethod ε kind) where
  capacity : Fin a.n → ℝ
  upper : Fin a.n → ℝ
  released : Fin a.n → ℝ
  capacity_nonneg : ∀ i, 0 ≤ capacity i
  released_nonneg : ∀ i, 0 ≤ released i
  conditions : FFConditions ε kind capacity upper released a.state
  capacity_fixed : ∀ i, i.val < a.state.opened → capacity i = a.capacity i
  upper_fixed : ∀ i, i.val < a.state.opened → upper i = a.upper i
  released_fixed : ∀ i, i.val < a.state.opened → released i = a.released i

def FFMethod.Replan.method {ε : ℝ} {kind : FFKind} {a : FFMethod ε kind}
    (p : a.Replan) : FFMethod ε kind :=
  ⟨a.n, p.capacity, p.upper, p.released, a.state,
    a.run.replan p.capacity_fixed p.upper_fixed,
    p.capacity_nonneg, p.released_nonneg, p.conditions⟩

end BinStretching.RuleOne
