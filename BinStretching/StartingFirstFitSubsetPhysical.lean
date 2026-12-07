module

public import BinStretching.StartingFirstFitSubset

/-! # A general heavy-bin subset yields a complete physical continuation -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators



noncomputable def FirstFitGood {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∃ heavyBins : Finset (Fin m), (3 + ε) / (4 - 2 * ε) * (m : ℝ) + 4 ≤ heavyBins.card ∧
    ∀ b ∈ heavyBins, 13 - 3 * ε ≤ s.assigned b

theorem SimpleFillUp.firstFitGood {m : ℕ} {ε : ℝ} {s : State m} (good : SimpleFillUp ε s) : FirstFitGood ε s := by
  refine ⟨selected s.tag Tag.completeBin, ?_, ?_⟩
  · rw [selected_card]; exact good.1
  · intro b member; exact good.2 b (by simpa [selected] using member)


end BinStretching.Starting
