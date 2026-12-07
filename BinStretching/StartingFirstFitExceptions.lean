module

public import BinStretching.StartingTopDonation

/-! # At most two intermediate-load bins outside the complete classes

This derives the exceptional-bin hypothesis of the First Fit good situation
from the actual starting-phase classes, for physical and assigned loads.
-/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

open scoped BigOperators

def Tag.middleBin (tag : Tag) : Bool := tag.half || tag == .large

theorem intermediate_load_middle {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (level : Fin m → ℝ)
    (upper : ∀ b, s.tag b ≠ .frozen → level b ≤ (s.virtual b).sum)
    (exactLevel : ∀ b, (s.tag b).exactContents = true → level b = (s.virtual b).sum)
    (b : Fin m) (outside : (s.tag b).completeBin = false)
    (low : 8 - 8 * ε < level b) (high : level b ≤ 9 - ε) : (s.tag b).middleBin = true := by
  have content := contents b
  cases tag : s.tag b <;> simp only [Tag.middleBin, Tag.half]
  all_goals try rfl
  all_goals simp only [tag, Tag.completeBin] at outside
  all_goals try contradiction
  all_goals simp only [tag] at content
  · have bound := upper b (by simp [tag])
    change s.virtual b = [] at content
    simp only [content, List.sum_nil] at bound
    linarith [hε.2]
  · have bound := upper b (by simp [tag])
    have small := content.2.2
    exfalso; linarith [hε.2]
  · have bound := upper b (by simp [tag])
    have quarter := content.quarterOne_level
    exfalso; linarith [quarter.2, hε.2]
  · have bound := upper b (by simp [tag])
    have pair := content.quarterTwo_level
    exfalso; linarith [pair.2]
  · have eq := exactLevel b (by simp [tag, Tag.exactContents])
    have big := content.quarterBig_level
    exfalso; linarith [hε.2]
  · have bound := upper b (by simp [tag])
    obtain ⟨x, nice, eq⟩ := content
    simp only [eq, List.sum_singleton] at bound
    exfalso; linarith [nice.2, hε.2]
  · have exactBin := exactLevel b (by simp [tag, Tag.exactContents])
    obtain ⟨x, y, niceX, niceY, eq⟩ := content
    simp only [eq, List.sum_cons, List.sum_nil] at exactBin
    exfalso; linarith [niceX.1, niceY.1, hε.1]

theorem middleBin_count {m : ℕ} (tags : Partition m) :
    count tags Tag.middleBin = count tags Tag.half + tagCount tags .large := by
  simp only [count, tagCount, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _; cases tags b <;> decide

theorem firstFit_exception_card {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (middle : MiddleInvariant s.tag) (level : Fin m → ℝ)
    (upper : ∀ b, s.tag b ≠ .frozen → level b ≤ (s.virtual b).sum)
    (exactLevel : ∀ b, (s.tag b).exactContents = true → level b = (s.virtual b).sum) :
    (Finset.univ.filter (fun b => (s.tag b).completeBin = false ∧ 8 - 8 * ε < level b ∧ level b ≤ 9 - ε)).card ≤ 2 := by
  have subset : Finset.univ.filter (fun b => (s.tag b).completeBin = false ∧ 8 - 8 * ε < level b ∧ level b ≤ 9 - ε) ⊆
      selected s.tag Tag.middleBin := by
    intro b member
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member
    simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
    exact intermediate_load_middle hε contents level upper exactLevel b member.1 member.2.1 member.2.2
  have bound := Finset.card_le_card subset
  rw [selected_card, middleBin_count] at bound
  have half := middle.1
  have large := middle.2
  omega

theorem Result.firstFit_physical_exceptions {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) :
    (Finset.univ.filter (fun b => (result.final.tag b).completeBin = false ∧
      8 - 8 * ε < (result.final.physical b).sum ∧ (result.final.physical b).sum ≤ 9 - ε)).card ≤ 2 :=
  firstFit_exception_card hε result.history.state.ready.contents result.history.state.middle _
    result.history.state.ready.physical_virtual_upper (fun b exactTag => (result.exactBins b exactTag).1.sum_eq)

theorem Result.firstFit_assigned_exceptions {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) :
    (Finset.univ.filter (fun b => (result.final.tag b).completeBin = false ∧
      8 - 8 * ε < result.final.assigned b ∧ result.final.assigned b ≤ 9 - ε)).card ≤ 2 :=
  firstFit_exception_card hε result.history.state.ready.contents result.history.state.middle _
    result.history.state.ready.upper (fun b exactTag => (result.exactBins b exactTag).2.trans (result.exactBins b exactTag).1.sum_eq)

end BinStretching.Starting
