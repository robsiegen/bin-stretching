module

public import BinStretching.FillUpBinSelection

/-! # Fixed initial marking and the initial beta parameter

The supplied list is the accounting order, including bins already removed
at initialization. The last e bins, or the whole list if shorter, remain
marked throughout the execution.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

def markRightmost {m : ℕ} (e : ℕ) (accountingOrder : List (Fin m)) : Finset (Fin m) :=
  (accountingOrder.drop (accountingOrder.length - e)).toFinset

theorem markRightmost_spec {m : ℕ} (e : ℕ) (order : List (Fin m)) (b : Fin m) :
    b ∈ markRightmost e order ↔ b ∈ order.drop (order.length - e) := by simp [markRightmost]

theorem markRightmost_card {m : ℕ} (e : ℕ) (order : List (Fin m)) (nodup : order.Nodup) :
    (markRightmost e order).card = min e order.length := by
  unfold markRightmost
  rw [List.toFinset_card_of_nodup nodup.drop, List.length_drop]
  omega


noncomputable def markedBeta {m : ℕ} (ε : ℝ) (accounting : Fin m → ℝ) (marked : Finset (Fin m)) : ℝ :=
  if h : marked.Nonempty then min (6 - 6 * ε) (marked.sup' h accounting) else 4 - 4 * ε

theorem markedBeta_nonempty {m : ℕ} (ε : ℝ) (accounting : Fin m → ℝ) (marked : Finset (Fin m))
    (h : marked.Nonempty) : markedBeta ε accounting marked = min (6 - 6 * ε) (marked.sup' h accounting) := by
  simp [markedBeta, h]

theorem markedBeta_empty {m : ℕ} (ε : ℝ) (accounting : Fin m → ℝ) :
    markedBeta ε accounting ∅ = 4 - 4 * ε := by simp [markedBeta]

theorem markedBeta_bound {m : ℕ} {ε : ℝ} (hε : Admissible ε)
    (accounting : Fin m → ℝ) (marked : Finset (Fin m)) : markedBeta ε accounting marked ≤ 6 - 6 * ε := by
  unfold markedBeta
  split_ifs
  · exact min_le_left _ _
  · linarith [hε.2]

noncomputable def Classes.fromAccountingOrder {m : ℕ} (ε : ℝ)
    (pairs lowKinds empty : Finset (Fin m)) (accounting : Fin m → ℝ) (order : List (Fin m)) : Classes m where
  pairs := pairs
  lowKinds := lowKinds
  empty := empty
  accounting := accounting
  marked := markRightmost empty.card order
  betaInitial := markedBeta ε accounting (markRightmost empty.card order)

theorem fromAccountingOrder_beta_bound {m : ℕ} {ε : ℝ} (hε : Admissible ε)
    (pairs lowKinds empty : Finset (Fin m)) (accounting : Fin m → ℝ) (order : List (Fin m)) :
    (Classes.fromAccountingOrder ε pairs lowKinds empty accounting order).betaInitial ≤ 6 - 6 * ε :=
  markedBeta_bound hε accounting _

end BinStretching.FillUpPolicy
