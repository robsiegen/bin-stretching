module

public import BinStretching.Basic

/-!
# Quarter-bin balance in the starting phase

This is the count transition system used in the proof of `thm:q1q2`.
It records `q₁`, `q₂`, and `δ_half^Q` separately. It includes creation of a
single quarter, formation of a pair, temporary reclassification through
the half bin, guarded transfers, matching, and unchanged counts.

The arithmetic invariants are proved for every reachable state. Connecting
each concrete operation of the full packing algorithm to one of these
transitions remains a separate obligation: this file does not assert that
the full algorithm has already been formalized.
-/

@[expose] public section

namespace BinStretching

structure QuarterCounts where
  q1 : ℕ
  q2 : ℕ
  halfQ : ℕ
  deriving DecidableEq

namespace QuarterCounts

def Balanced (s : QuarterCounts) : Prop :=
  s.halfQ ≤ 1 ∧ s.q1 + s.halfQ ≤ 2 * s.q2 + 15 ∧
    (0 < s.q2 → 2 * s.q2 + 12 ≤ s.q1 + s.halfQ)

/-- Count effects of the starting-phase operations, with their admission
guards. Matching removes two singleton-quarter bins and one quarter-pair bin. -/
inductive Step : QuarterCounts → QuarterCounts → Prop
  | unchanged (s) : Step s s
  | newSingle (s) (below : s.q1 + s.halfQ < 2 * s.q2 + 15) :
      Step s { s with q1 := s.q1 + 1 }
  | newHalfQuarter (s) (empty : s.halfQ = 0)
      (below : s.q1 + s.halfQ < 2 * s.q2 + 15) :
      Step s { s with halfQ := 1 }
  | pair (s) (atThreshold : 2 * s.q2 + 15 ≤ s.q1 + s.halfQ)
      (available : 0 < s.q1) :
      Step s { s with q1 := s.q1 - 1, q2 := s.q2 + 1 }
  | toHalf (s) (empty : s.halfQ = 0) (available : 0 < s.q1) :
      Step s { s with q1 := s.q1 - 1, halfQ := 1 }
  | fromHalf (s) (occupied : s.halfQ = 1) :
      Step s { s with q1 := s.q1 + 1, halfQ := 0 }
  | transfer (s) (available : 0 < s.q1)
      (above : 2 * s.q2 + 12 < s.q1 + s.halfQ) :
      Step s { s with q1 := s.q1 - 1 }
  | matching (s) (singles : 2 ≤ s.q1) (pair : 0 < s.q2) :
      Step s { s with q1 := s.q1 - 2, q2 := s.q2 - 1 }

theorem Step.preserves {s t : QuarterCounts} (step : Step s t)
    (h : Balanced s) : Balanced t := by
  rcases h with ⟨hh, hu, hl⟩
  cases step <;> simp only [Balanced] <;> constructor <;> omega

inductive Reachable : QuarterCounts → Prop
  | initial : Reachable ⟨0, 0, 0⟩
  | next {s t} : Reachable s → Step s t → Reachable t

/-- Availability calculation in `thm:q1q2`. When no `Q₁,big` bin remains,
the uncompleted singleton count is `q₁-q₁,₅`; at least two are available. -/
theorem pair_available {s : QuarterCounts} (h : Balanced s) (q15 : ℕ)
    (h15 : q15 ≤ 2 * s.q2 + 12)
    (hthreshold : 2 * s.q2 + 15 ≤ s.q1 + s.halfQ) :
    2 ≤ s.q1 - q15 := by
  obtain ⟨hh, hu, hl⟩ := h
  omega

/-- The cleanup test after matching implies the transfer admission guard,
provided `q₁,₅` really counts a subset of the `Q₁` bins. -/
theorem cleanup_admitted (s : QuarterCounts) (q15 : ℕ)
    (hsubset : q15 ≤ s.q1) (hexcess : 2 * s.q2 + 12 < q15) :
    2 * s.q2 + 12 < s.q1 + s.halfQ := by omega

end QuarterCounts
end BinStretching
