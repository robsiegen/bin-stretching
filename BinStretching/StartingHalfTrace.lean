module

public import BinStretching.StartingHalfArrivals

/-! # A surviving loaded half bin excludes all intervening half arrivals -/

@[expose] public section

namespace BinStretching.Starting

theorem FirstFitAvoidingTrace.no_half_with_loaded {m : ℕ} {ε : ℝ} {s t : State m} {input past : List ℝ}
    (execution : FirstFitAvoidingTrace ε s input t) (history : HistoryInvariant ε past s)
    (hε : Admissible ε) (nonneg : ∀ x ∈ input, 0 ≤ x)
    (dense : DenseComplete ε s) (frozen : FrozenInvariant ε s) (low : count s.tag Tag.lowStart = 0)
    (noSix : ∀ b, ((t.virtual b).map (bigWeight ε)).sum < 6)
    (b : Fin m) (loaded : t.tag b = .halfSmall ∨ t.tag b = .halfQuarter) :
    ∀ x ∈ input, classify ε x ≠ .half := by
  induction execution generalizing past with
  | nil => simp
  | @cons s next t x rest notFirstFit step later ih =>
    have nextLow := advance_no_low_before_simpleFillUp hε frozen dense low (fun simple => notFirstFit simple.firstFitGood) step
    have nextOrigin := later.loaded_half_origin hε (dense.advance step) (frozen_advance frozen step) nextLow b loaded
    have nextLoaded : next.tag b = .halfSmall ∨ next.tag b = .halfQuarter := by rw [nextOrigin]; exact loaded
    have oldOrigin := advance_loaded_half_origin hε dense frozen low notFirstFit step b nextLoaded
    have oldHalf : (s.tag b).half = true := by
      rw [oldOrigin]; rcases nextLoaded with tag | tag <;> simp [tag, Tag.half]
    have nextHalf : (next.tag b).half = true := by
      rcases nextLoaded with tag | tag <;> simp [tag, Tag.half]
    have nextNoSix := run_no_six_before hε later.trace.run noSix
    have notHalf : classify ε x ≠ .half := by
      intro kind
      have zero := advance_half_eliminates history hε kind (count_positive s.tag Tag.half b oldHalf) step nextNoSix
      have positive := count_positive next.tag Tag.half b nextHalf
      omega
    have tail := ih (history.advance hε (nonneg x (by simp)) step)
      (fun y member => nonneg y (List.mem_cons_of_mem _ member)) (dense.advance step) (frozen_advance frozen step)
      nextLow noSix loaded
    intro y member
    rcases List.mem_cons.mp member with rfl | later
    · exact notHalf
    · exact tail y later


end BinStretching.Starting
