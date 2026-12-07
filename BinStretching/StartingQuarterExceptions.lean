module

public import BinStretching.StartingAccounting

/-! # Constructing the quarter exception set from actual bin identities -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

def quarterSingletons {m : ℕ} (s : Partition m) : Finset (Fin m) :=
  selected s (fun tag => tag.q1 || tag == .halfQuarter)

theorem quarterSingletons_card {m : ℕ} (s : Partition m) :
    (quarterSingletons s).card = (quarterCounts s).q1 + (quarterCounts s).halfQ := by
  rw [quarterSingletons, selected_card]
  simp only [quarterCounts, tagCount, count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _; cases s b <;> decide

structure QuarterRecipients {m : ℕ} (s : Partition m) where
  bins : Finset (Fin m)
  subset : bins ⊆ quarterSingletons s
  card : bins.card = 2 * (quarterCounts s).q2

def QuarterRecipients.exceptions {m : ℕ} {s : Partition m} (recipients : QuarterRecipients s) : Finset (Fin m) :=
  quarterSingletons s \ recipients.bins

theorem quarterRecipients_exists {m : ℕ} {s : Partition m} (balanced : (quarterCounts s).Balanced) :
    Nonempty (QuarterRecipients s) := by
  have enough : 2 * (quarterCounts s).q2 ≤ (quarterSingletons s).card := by
    rw [quarterSingletons_card]
    by_cases zero : (quarterCounts s).q2 = 0
    · simp [zero]
    · have bound := balanced.2.2 (Nat.pos_of_ne_zero zero)
      omega
  obtain ⟨bins, subset, card⟩ := Finset.exists_subset_card_eq enough
  exact ⟨⟨bins, subset, card⟩⟩

noncomputable def quarterRecipients {m : ℕ} {s : Partition m} (balanced : (quarterCounts s).Balanced) : QuarterRecipients s :=
  Classical.choice (quarterRecipients_exists balanced)

theorem QuarterRecipients.exceptions_bound {m : ℕ} {s : Partition m} (recipients : QuarterRecipients s)
    (balanced : (quarterCounts s).Balanced) : recipients.exceptions.card ≤ 15 := by
  rw [exceptions, Finset.card_sdiff_of_subset recipients.subset, recipients.card, quarterSingletons_card]
  have bound := balanced.2.1
  omega

noncomputable def redistributed {m : ℕ} (ε : ℝ) (s : State m) (recipients : QuarterRecipients s.tag) (b : Fin m) : ℝ :=
  s.assigned b + (if b ∈ recipients.bins then 1 - ε else 0) - (if (s.tag b).q2 then 2 * (1 - ε) else 0)

end BinStretching.Starting
