module

public import BinStretching.StartingWeightBasedResolution

/-! # Fallback retains the manuscript's historical quarter-bin restriction -/

@[expose] public section

namespace BinStretching.Starting.Fallback

attribute [local instance] Classical.propDecidable

def QuarterCoherent {m : ℕ} (s : State m) : Prop := s.quarterOther ⊆ s.other

theorem quarterRestricted_quarterFirst {m : ℕ} {ε h q : ℝ} {s : State m} (b : Fin m)
    (tag : s.raw.tag b = .halfQuarter) (items : s.raw.virtual b = [h, q])
    (quarter : ItemKind.quarter.Range ε q) : quarterRestricted ε s b := by
  refine Or.inl ⟨tag, q, by simp [items], ?_⟩
  simp [classify, not_le.mpr quarter.1, quarter.2]

theorem quarterRestricted_halfFirst {m : ℕ} {ε h q : ℝ} {s : State m} (hε : Admissible ε) (b : Fin m)
    (items : s.raw.virtual b = [q, h]) (half : ItemKind.half.Range ε h) (clean : b ∉ s.quarterOther) :
    ¬quarterRestricted ε s b := by
  rintro (⟨_, y, last, kind⟩ | marked)
  · have eq : h = y := by simpa [items] using last
    subst y
    have range := classify_range ε h
    rw [kind] at range
    linarith [half.1, range.2, hε.1]
  · exact clean marked

end BinStretching.Starting.Fallback
