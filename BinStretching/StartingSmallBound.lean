module

public import BinStretching.StartingSmallDispatch

/-! # At most two genuinely deficient small-item bins -/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

theorem Ready.smallPart_nonneg {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (b : Fin m) (x : ℝ) (member : x ∈ smallPart ε (s.virtual b)) : 0 ≤ x :=
  ready.virtual_nonneg b x (List.mem_filter.mp member).1

theorem lowSmall_item_upper {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (b : Fin m) (low : LowSmall ε s b) (x : ℝ) (member : x ∈ smallPart ε (s.virtual b)) : x ≤ 3 - 3 * ε := by
  have range : ItemKind.small.Range ε x := by simpa using (List.mem_filter.mp member).2
  rcases range with small | high
  · exact small
  · have bound := List.single_le_sum (ready.smallPart_nonneg b) x member
    linarith [low.2, high.1]

theorem no_three_lowSmall {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (rejects : SmallRejection ε s) (i j k : Fin m)
    (first : LowSmall ε s i) (second : LowSmall ε s j) (third : LowSmall ε s k)
    (ij : s.order.idxOf i < s.order.idxOf j) (jk : s.order.idxOf j < s.order.idxOf k) : False := by
  have jcontents := (ready.contents j).smallPart_contents hε second.1
  have kcontents := (ready.contents k).smallPart_contents hε third.1
  have singleton : ∃ x, smallPart ε (s.virtual j) = [x] := by
    apply list_singleton_of_small_sum (2 - 2 * ε) _ jcontents.1 (ready.smallPart_nonneg j)
    · intro x member
      have rejected := rejects i j first second ij x member
      linarith [first.2]
    · linarith [second.2]
  obtain ⟨x, eq⟩ := singleton
  have small := lowSmall_item_upper ready j second x (by simp [eq])
  obtain ⟨y, member⟩ : ∃ y, y ∈ smallPart ε (s.virtual k) := by
    cases values : smallPart ε (s.virtual k) with
    | nil => exact False.elim (kcontents.1 values)
    | cons y ys => exact ⟨y, by simp⟩
  have other := lowSmall_item_upper ready k third y member
  have rejected := rejects j k second third jk y member
  rw [eq, List.sum_singleton] at rejected
  linarith

theorem lowSmall_card_le_two {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (used : Used s) (rejects : SmallRejection ε s) :
    (Finset.univ.filter (LowSmall ε s)).card ≤ 2 := by
  classical
  by_contra tooMany
  obtain ⟨a, b, c, am, bm, cm, ab, ac, bc⟩ := Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge tooMany)
  have alow : LowSmall ε s a := (Finset.mem_filter.mp am).2
  have blow : LowSmall ε s b := (Finset.mem_filter.mp bm).2
  have clow : LowSmall ε s c := (Finset.mem_filter.mp cm).2
  have ab' : s.order.idxOf a ≠ s.order.idxOf b := fun eq => ab ((List.idxOf_inj (used.small_member a alow.1)).mp eq)
  have ac' : s.order.idxOf a ≠ s.order.idxOf c := fun eq => ac ((List.idxOf_inj (used.small_member a alow.1)).mp eq)
  have bc' : s.order.idxOf b ≠ s.order.idxOf c := fun eq => bc ((List.idxOf_inj (used.small_member b blow.1)).mp eq)
  rcases lt_or_gt_of_ne ab' with ab' | ba'
  · rcases lt_or_gt_of_ne bc' with bc' | cb'
    · exact no_three_lowSmall ready hε rejects a b c alow blow clow ab' bc'
    · rcases lt_or_gt_of_ne ac' with ac' | ca'
      · exact no_three_lowSmall ready hε rejects a c b alow clow blow ac' cb'
      · exact no_three_lowSmall ready hε rejects c a b clow alow blow ca' ab'
  · rcases lt_or_gt_of_ne ac' with ac' | ca'
    · exact no_three_lowSmall ready hε rejects b a c blow alow clow ba' ac'
    · rcases lt_or_gt_of_ne bc' with bc' | cb'
      · exact no_three_lowSmall ready hε rejects b c a blow clow alow bc' ca'
      · exact no_three_lowSmall ready hε rejects c b a clow blow alow cb' ba'

end BinStretching.Starting
