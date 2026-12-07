module

public import BinStretching.PoolRemovals

/-! # Exact special/outside classification of a removal batch -/

@[expose] public section

namespace BinStretching.BinPool

theorem close_outside {m : ℕ} (s : State m) (b : Fin m) :
    (close s b).closedOutside = if b ∈ s.special then s.closedOutside else insert b s.closedOutside := by
  unfold close
  split_ifs <;> rfl

theorem RemovalBatch.outside {m : ℕ} {removed : Finset (Fin m)} {s t : State m}
    (h : RemovalBatch removed s t) : t.closedOutside = s.closedOutside ∪ (removed \ s.special) := by
  induction h with
  | nil => simp
  | @cons removed s t b fresh unused touched rest ih =>
    rw [ih, close_outside, close_special]
    by_cases hb : b ∈ s.special
    · rw [ite_eq_left hb]
      ext i
      by_cases he : i = b
      · subst i
        simp [fresh, hb]
      · simp [he]
    · rw [ite_eq_right hb]
      ext i
      by_cases he : i = b
      · subst i
        simp [hb]
      · simp [he]

theorem RemovalBatch.outside_unchanged {m : ℕ} {removed : Finset (Fin m)} {s t : State m}
    (h : RemovalBatch removed s t) (hd : removed ⊆ s.special) : t.closedOutside = s.closedOutside := by
  rw [h.outside, Finset.sdiff_eq_empty_iff_subset.mpr hd, Finset.union_empty]

end BinStretching.BinPool
