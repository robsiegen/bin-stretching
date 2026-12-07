module

public import BinStretching.StartingBigThreat

/-! # Weight threat bounds apply to bins with actual blocking loads -/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

theorem outside_blocking_classes_upper {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (level : Fin m → ℝ)
    (upper : ∀ b, s.tag b ≠ .frozen → level b ≤ (s.virtual b).sum)
    (b : Fin m) (outside : (s.tag b).topBlockedWithoutPair = false) :
    level b ≤ 8 - 8 * ε ∧ (s.tag b ≠ .quarterTwo → level b ≤ 6 - 2 * ε) := by
  have content := contents b
  cases tag : s.tag b <;> simp only [tag, Tag.topBlockedWithoutPair] at outside
  all_goals try contradiction
  all_goals have bound := upper b (by simp [tag])
  all_goals rw [tag] at content
  · change s.virtual b = [] at content
    simp only [content, List.sum_nil] at bound
    constructor
    · linarith [hε.2]
    · intro _; linarith [hε.2]
  · have small := content.2.2
    constructor
    · linarith [hε.2]
    · intro _; linarith [hε.1]
  · have quarter := content.quarterOne_level
    constructor
    · linarith [quarter.2, hε.2]
    · intro _; linarith [quarter.2, hε.1]
  · have pair := content.quarterTwo_level
    exact ⟨bound.trans pair.2, fun no => False.elim (no rfl)⟩
  · obtain ⟨x, nice, eq⟩ := content
    simp only [eq, List.sum_singleton] at bound
    constructor
    · linarith [nice.2, hε.2]
    · intro _; linarith [nice.2]


theorem top_blocked_card_no_pairs {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (level : Fin m → ℝ)
    (upper : ∀ b, s.tag b ≠ .frozen → level b ≤ (s.virtual b).sum)
    (noPairs : tagCount s.tag .quarterTwo = 0) :
    (Finset.univ.filter (fun b => 6 - 2 * ε < level b)).card ≤ count s.tag Tag.topBlockedWithoutPair := by
  rw [← selected_card]
  apply Finset.card_le_card
  intro b member
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member
  simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra outside
  have no : (s.tag b).topBlockedWithoutPair = false := Bool.eq_false_iff.mpr outside
  have notPair : s.tag b ≠ .quarterTwo := by
    intro tag
    have positive := count_positive s.tag (· == Tag.quarterTwo) b (by simp [tag])
    change 0 < tagCount s.tag .quarterTwo at positive
    omega
  have bound := (outside_blocking_classes_upper hε contents level upper b no).2 notPair
  linarith

theorem Ready.physical_virtual_upper {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (b : Fin m) (live : s.tag b ≠ .frozen) :
    (s.physical b).sum ≤ (s.virtual b).sum :=
  (ready.account.2.2 b live).trans (ready.upper b live)





end BinStretching.Starting
