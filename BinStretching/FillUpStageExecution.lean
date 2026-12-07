module

public import BinStretching.FillUpDispatch

/-! # Stage changes preserve the unpacked input

Ending Stage 1 assigns its final zero, one or two sources before clearing
the two retiring methods. Stage 3 clears only the earlier large-plus
period. The other active groups survive, including inherited low bins.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

theorem OpeningFunding.quarter_exists {m : ℕ} (s : StageOneFunding.State m)
    (running : s.finished = false) (available : s.available.Nonempty) :
    ∃ t, OpeningFunding .quarter s t := by
  obtain ⟨b, hb⟩ := available
  exact ⟨StageOneFunding.quarter s b, .quarter s running b hb⟩

theorem OpeningFunding.large_exists {m : ℕ} (s : StageOneFunding.State m)
    (running : s.finished = false) (available : 3 ≤ s.available.card) :
    ∃ t, OpeningFunding .large s t := by
  obtain ⟨selected, subset, count⟩ := Finset.exists_subset_card_eq available
  exact ⟨StageOneFunding.large s selected, .large s running selected subset count⟩

section

variable {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}

end
end BinStretching.RuleOne.Controller
