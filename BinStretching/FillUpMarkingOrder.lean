module

public import BinStretching.FillUpMarking

/-! # The initial marks form a suffix of the accounting order -/

@[expose] public section

namespace BinStretching.FillUpPolicy

theorem markRightmost_unmarked_before {m : ℕ} (e : ℕ) (order : List (Fin m))
    (relation : Fin m → Fin m → Prop) (ordered : order.Pairwise relation)
    (a b : Fin m) (member : a ∈ order) (unmarked : a ∉ markRightmost e order)
    (marked : b ∈ markRightmost e order) : relation a b := by
  have split : (order.take (order.length - e) ++ order.drop (order.length - e)).Pairwise relation := by
    simpa only [List.take_append_drop] using ordered
  have before : a ∈ order.take (order.length - e) := by
    have both : a ∈ order.take (order.length - e) ++ order.drop (order.length - e) := by
      simpa only [List.take_append_drop] using member
    rcases List.mem_append.mp both with before | after
    · exact before
    · exact False.elim (unmarked ((markRightmost_spec _ _ _).mpr after))
  exact (List.pairwise_append.mp split).2.2 a before b ((markRightmost_spec _ _ _).mp marked)


end BinStretching.FillUpPolicy
