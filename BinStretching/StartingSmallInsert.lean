module

public import BinStretching.StartingSmallOrder

/-! # Preservation of surviving small-bin rejection certificates -/

@[expose] public section

namespace BinStretching.Starting

theorem put_lowSmall_other {m : ℕ} {ε x : ℝ} {s : State m} {b i : Fin m} {tag : Tag}
    (different : i ≠ b) : LowSmall ε (put s b x tag) i ↔ LowSmall ε s i := by
  simp only [LowSmall, put, Function.update_of_ne different]

theorem put_smallRejection_removed {m : ℕ} {ε x : ℝ} {s : State m} (used : Used s)
    (before : SmallRejection ε s) (b : Fin m) (tag : Tag) (removed : tag.smallBin = false) :
    SmallRejection ε (put s b x tag) := by
  intro i j first second order y member
  have different : ∀ a, LowSmall ε (put s b x tag) a → a ≠ b := by
    intro a low same
    subst a
    simp only [LowSmall, put, Function.update_self, removed, Bool.false_eq_true, false_and] at low
  have ib := different i first
  have jb := different j second
  have ilow := (put_lowSmall_other ib).mp first
  have jlow := (put_lowSmall_other jb).mp second
  simp only [put, Function.update_of_ne ib, Function.update_of_ne jb] at member ⊢
  have earlier : s.order.idxOf i < s.order.idxOf j := by
    simpa only [put, recordFirstUse_idx s.order b i (used.small_member i ilow.1),
      recordFirstUse_idx s.order b j (used.small_member j jlow.1)] using order
  exact before i j ilow jlow earlier y member

theorem put_smallRejection_same {m : ℕ} {ε x : ℝ} {s : State m} (used : Used s)
    (before : SmallRejection ε s) (b : Fin m) (tag : Tag) (small : (s.tag b).smallBin = true)
    (parts : smallPart ε (x :: s.virtual b) = smallPart ε (s.virtual b)) : SmallRejection ε (put s b x tag) := by
  have eq : ∀ i, smallPart ε ((put s b x tag).virtual i) = smallPart ε (s.virtual i) := by
    intro i
    by_cases same : i = b
    · subst i; simpa only [put, Function.update_self] using parts
    · simp [put, same]
  have low : ∀ i, LowSmall ε (put s b x tag) i → LowSmall ε s i := by
    intro i after
    refine ⟨?_, ?_⟩
    · by_cases same : i = b
      · subst i; exact small
      · simpa only [put, Function.update_of_ne same] using after.1
    · simpa only [eq i] using after.2
  have orderEq : (put s b x tag).order = s.order := by
    simp only [put, recordFirstUse, used.small_member b small, ite_true]
  intro i j first second order y member
  rw [eq j] at member
  change 6 - 6 * ε < (smallPart ε ((put s b x tag).virtual i)).sum + y
  rw [eq i]
  exact before i j (low i first) (low j second) (by simpa only [orderEq] using order) y member

theorem put_smallRejection_add {m : ℕ} {ε x : ℝ} {s : State m} (used : Used s)
    (before : SmallRejection ε s) (b : Fin m) (tag : Tag) (small : (s.tag b).smallBin = true)
    (size : ItemKind.small.Range ε x) (nonneg : 0 ≤ x)
    (rejects : ∀ i, LowSmall ε s i → s.order.idxOf i < s.order.idxOf b →
      6 - 6 * ε < (smallPart ε (s.virtual i)).sum + x) : SmallRejection ε (put s b x tag) := by
  let next := put s b x tag
  have parts : ∀ i, smallPart ε (next.virtual i) =
      if i = b then x :: smallPart ε (s.virtual i) else smallPart ε (s.virtual i) := by
    intro i
    by_cases same : i = b
    · subst i; simp only [next, put, Function.update_self, ite_true, smallPart_cons_small _ size]
    · simp only [next, put, Function.update_of_ne same, same, ite_false]
  have grows : ∀ i, (smallPart ε (s.virtual i)).sum ≤ (smallPart ε (next.virtual i)).sum := by
    intro i
    rw [parts i]
    split_ifs
    · simp only [List.sum_cons]; linarith
    · rfl
  have oldLow : ∀ i, LowSmall ε next i → LowSmall ε s i := by
    intro i low
    refine ⟨?_, lt_of_le_of_lt (grows i) low.2⟩
    by_cases same : i = b
    · subst i; exact small
    · simpa only [next, put, Function.update_of_ne same] using low.1
  have orderEq : next.order = s.order := by simp only [next, put, recordFirstUse, used.small_member b small, ite_true]
  intro i j first second order y member
  have earlier : s.order.idxOf i < s.order.idxOf j := by
    change next.order.idxOf i < next.order.idxOf j at order
    rw [orderEq] at order
    exact order
  change y ∈ smallPart ε (next.virtual j) at member
  rw [parts j] at member
  have result : 6 - 6 * ε < (smallPart ε (s.virtual i)).sum + y := by
    by_cases same : j = b
    · rw [ite_eq_left same] at member
      rcases List.mem_cons.mp member with rfl | old
      · exact rejects i (oldLow i first) (by simpa only [same] using earlier)
      · exact before i j (oldLow i first) (oldLow j second) earlier y old
    · rw [ite_eq_right same] at member
      exact before i j (oldLow i first) (oldLow j second) earlier y member
  have growth := grows i
  change 6 - 6 * ε < (smallPart ε (next.virtual i)).sum + y
  linarith

theorem put_smallRejection_new {m : ℕ} {ε x : ℝ} {s : State m} (used : Used s)
    (before : SmallRejection ε s) (b : Fin m) (tag : Tag)
    (parts : smallPart ε (x :: s.virtual b) = [x])
    (last : ∀ i, LowSmall ε s i → ¬(recordFirstUse s.order b).idxOf b < (recordFirstUse s.order b).idxOf i)
    (rejects : ∀ i, LowSmall ε s i → 6 - 6 * ε < (smallPart ε (s.virtual i)).sum + x) :
    SmallRejection ε (put s b x tag) := by
  intro i j first second order y member
  have distinct : i ≠ j := by intro same; subst j; exact Nat.lt_irrefl _ order
  by_cases ib : i = b
  · subst i
    have jb := distinct.symm
    have old := (put_lowSmall_other jb).mp second
    exact False.elim (last j old order)
  have ilow := (put_lowSmall_other ib).mp first
  by_cases jb : j = b
  · subst j
    simp only [put, Function.update_self, parts, List.mem_singleton] at member
    subst y
    simpa only [put, Function.update_of_ne ib] using rejects i ilow
  · have jlow := (put_lowSmall_other jb).mp second
    simp only [put, Function.update_of_ne ib, Function.update_of_ne jb] at member ⊢
    have earlier : s.order.idxOf i < s.order.idxOf j := by
      simpa only [put, recordFirstUse_idx s.order b i (used.small_member i ilow.1),
        recordFirstUse_idx s.order b j (used.small_member j jlow.1)] using order
    exact before i j ilow jlow earlier y member

end BinStretching.Starting
