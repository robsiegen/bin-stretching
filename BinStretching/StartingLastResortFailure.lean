module

public import BinStretching.StartingCheckpointResolution

/-! # Before fallback, only a half or large item can fail the last-resort search -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

theorem lastResort_none {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) :
    lastResort ε s x = none ↔ ∀ b, s.tag b ≠ .frozen → 18 - 2 * ε < s.assigned b + x := by
  unfold lastResort
  rw [bestAccept_none]
  constructor
  · intro absent b active
    exact lt_of_not_ge (fun fits => absent b (allBins_mem s b) ⟨active, fits⟩)
  · intro rejects b _ ⟨active, fits⟩
    exact not_lt_of_ge fits (rejects b active)

theorem lastResort_failure_load {m : ℕ} {ε x threshold : ℝ} {s : State m}
    (frozen : FrozenInvariant ε s) (thresholdBound : threshold ≤ 14 + 2 * ε)
    (size : threshold + x ≤ 18 - 2 * ε) (failed : lastResort ε s x = none) :
    ∀ b, threshold < s.assigned b := by
  intro b
  by_cases fixed : s.tag b = .frozen
  · exact thresholdBound.trans_lt (frozen b fixed)
  · have rejection := (lastResort_none ε s x).mp failed b fixed
    linarith




end BinStretching.Starting
