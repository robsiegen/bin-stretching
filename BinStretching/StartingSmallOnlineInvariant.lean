module

public import BinStretching.StartingSmallOnline

/-! # The assigned-load certificate is preserved after each small arrival -/

@[expose] public section

namespace BinStretching.Starting.SmallOnline

open scoped BigOperators

theorem advance_invariants {m : ℕ} {ε x : ℝ} (positive : 0 < m) (s : State m)
    (frozen : Fin m → Prop) (frozenHigh : ∀ b, frozen b → 12 < s.assigned b)
    (physicalUpper : ∀ b, ¬frozen b → (s.physical b).sum ≤ s.assigned b)
    (size : 0 ≤ x ∧ x ≤ 6 - 2 * ε) (volume : (∑ b, s.assigned b) + x ≤ 12 * (m : ℝ)) :
    (∀ b, frozen b → 12 < (advance positive s x).assigned b) ∧
    (∀ b, ¬frozen b → ((advance positive s x).physical b).sum ≤ (advance positive s x).assigned b) ∧
    (∑ b, (advance positive s x).assigned b) = (∑ b, s.assigned b) + x ∧
    PackingRun (fun _ => 18 - 2 * ε) s.physical [x] (advance positive s x).physical := by
  classical
  let b := chooseBin positive s.assigned
  have low : s.assigned b ≤ 12 := chooseBin_load positive s.assigned (by linarith [size.1])
  have active : ¬frozen b := fun fixed => not_lt_of_ge low (frozenHigh b fixed)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i fixed
    have different : i ≠ b := fun same => active (same ▸ fixed)
    simpa only [advance, b, Function.update_of_ne different] using frozenHigh i fixed
  · intro i live
    by_cases same : i = b
    · subst i
      simp only [advance, b, Function.update_self, List.sum_cons]
      linarith [physicalUpper b active]
    · simpa only [advance, b, Function.update_of_ne same] using physicalUpper i live
  · dsimp only [advance]
    rw [sum_update_value]
    ring
  · exact .cons b x size.1 (by linarith [physicalUpper b active, size.2]) (.nil _)

end BinStretching.Starting.SmallOnline
