module

public import BinStretching.StartingCompleteVolume

/-! # A volume potential retaining the two small-bin exceptions -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

def Tag.heavyComplete : Tag → Bool
  | .complete | .frozen => true
  | _ => false

noncomputable def heavyContribution {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : ℝ :=
  if (s.tag b).heavyComplete then
    (if Swappable ε s b then min (s.assigned b) (12 + 4 * ε) else s.assigned b) - (12 + 4 * ε)
  else if LowSmall ε s b then -(12 + 4 * ε) else 0

noncomputable def heavyPotential {m : ℕ} (ε : ℝ) (s : State m) : ℝ :=
  ∑ b, heavyContribution ε s b

def HeavyVolumeInvariant {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  0 < count s.tag Tag.lowStart → -2 * (12 + 4 * ε) ≤ heavyPotential ε s

theorem heavyContribution_not_complete {m : ℕ} {ε : ℝ} {s : State m} (b : Fin m)
    (tag : (s.tag b).heavyComplete = false) :
    heavyContribution ε s b = if LowSmall ε s b then -(12 + 4 * ε) else 0 := by
  simp [heavyContribution, tag]

theorem heavyContribution_complete_nonneg {m : ℕ} {ε : ℝ} {s : State m} (b : Fin m)
    (tag : (s.tag b).heavyComplete = true) (heavy : 12 + 4 * ε ≤ s.assigned b) :
    0 ≤ heavyContribution ε s b := by
  simp only [heavyContribution, tag, ite_true]
  split_ifs
  · rw [min_eq_right heavy]; simp
  · linarith

theorem heavyContribution_lower {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (b : Fin m) (nonneg : 0 ≤ s.assigned b) :
    -(12 + 4 * ε) ≤ heavyContribution ε s b := by
  have positive : 0 ≤ 12 + 4 * ε := by linarith [hε.1]
  unfold heavyContribution
  split_ifs
  · have := le_min nonneg positive; linarith
  · linarith
  · rfl
  · linarith

theorem heavyContribution_source_nonpos {m : ℕ} {ε : ℝ} {s : State m}
    (b : Fin m) (source : Swappable ε s b) : heavyContribution ε s b ≤ 0 := by
  simp only [heavyContribution, source.1, Tag.heavyComplete, ite_true, source]
  exact sub_nonpos.mpr (min_le_right _ _)

theorem heavyContribution_not_source {m : ℕ} {ε : ℝ} {s : State m} (b : Fin m)
    (tag : (s.tag b).heavyComplete = true) (notSource : ¬Swappable ε s b) :
    heavyContribution ε s b = s.assigned b - (12 + 4 * ε) := by
  simp [heavyContribution, tag, notSource]

theorem heavyContribution_other {m : ℕ} {ε : ℝ} {s : State m} (b : Fin m)
    (tag : (s.tag b).heavyComplete = false) (notLow : ¬LowSmall ε s b) :
    heavyContribution ε s b = 0 := by simp [heavyContribution, tag, notLow]

theorem heavyContribution_complete_upper {m : ℕ} {ε : ℝ} {s : State m} (b : Fin m)
    (tag : (s.tag b).heavyComplete = true) :
    heavyContribution ε s b ≤ s.assigned b - (12 + 4 * ε) := by
  simp only [heavyContribution, tag, ite_true]
  split_ifs
  · exact sub_le_sub_right (min_le_left _ _) _
  · rfl

theorem heavyContribution_congr {m : ℕ} {ε : ℝ} {s t : State m} (b : Fin m)
    (tag : s.tag b = t.tag b) (assigned : s.assigned b = t.assigned b)
    (virtual : s.virtual b = t.virtual b) : heavyContribution ε s b = heavyContribution ε t b := by
  have source : Swappable ε s b ↔ Swappable ε t b := by simp only [Swappable, tag, virtual]
  have low : LowSmall ε s b ↔ LowSmall ε t b := by simp only [LowSmall, tag, virtual]
  by_cases hs : Swappable ε t b <;> by_cases hl : LowSmall ε t b <;>
    simp_all [heavyContribution]

theorem heavyContribution_complete_mono {m : ℕ} {ε : ℝ} {s t : State m} (b : Fin m)
    (old : (s.tag b).heavyComplete = true) (new : (t.tag b).heavyComplete = true)
    (grows : s.assigned b ≤ t.assigned b) (origin : Swappable ε t b → Swappable ε s b) :
    heavyContribution ε s b ≤ heavyContribution ε t b := by
  simp only [heavyContribution, old, new, ite_true]
  by_cases source : Swappable ε t b
  · simp only [source, origin source, ite_true]
    exact sub_le_sub_right (min_le_min_right _ grows) _
  · simp only [source, ite_false]
    split_ifs
    · exact sub_le_sub_right ((min_le_left _ _).trans grows) _
    · exact sub_le_sub_right grows _

end BinStretching.Starting
