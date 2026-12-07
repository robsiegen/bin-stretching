module

public import BinStretching.FillUpReserve

/-!
# Rule 3 as a running maximum

The list records the successive values of V/(10+6ε) minus the number
of outside removals, most recent first. At each update the promotion
count increases to the floor if that floor exceeds its previous value.
Rule 2 follows when this real-valued expression never falls by more
than six from an earlier value, including initialization at zero.
-/

@[expose] public section

namespace BinStretching

noncomputable def promotionCount : List ℝ → ℤ
  | [] => 0
  | x :: xs => max (promotionCount xs) ⌊x⌋





/-- A bound on every past real value also bounds the promotion count. -/
theorem promotionCount_le (xs : List ℝ) (bound : ℝ) (hb : 0 ≤ bound)
    (hx : ∀ x ∈ xs, x ≤ bound) : (promotionCount xs : ℝ) ≤ bound := by
  induction xs with
  | nil => simpa [promotionCount] using hb
  | cons x xs ih =>
    have htail := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    have hhead := (Int.floor_le x).trans (hx x List.mem_cons_self)
    by_cases h : promotionCount xs ≤ ⌊x⌋
    · simpa only [promotionCount, max_eq_right h] using hhead
    · simpa only [promotionCount, max_eq_left (le_of_not_ge h)] using htail

theorem promotionCount_bounded_drop (history : List ℝ) (current loss : ℝ)
    (hinit : -loss ≤ current)
    (hdrop : ∀ earlier ∈ history, earlier - loss ≤ current) :
    (promotionCount history : ℝ) - loss ≤ current := by
  have hp := promotionCount_le history (current + loss) (by linarith)
    (fun earlier he => by linarith [hdrop earlier he])
  linarith

/-- Rule 2, using the actual running-maximum counter rather than an
independent assumption about the promotion total. -/
theorem fillUp_rule_two_from_history {ε : ℝ} (hε : Admissible ε)
    (history : List ℝ) (V : ℝ) (outside : ℕ)
    (hinit : -6 ≤ V / (10 + 6 * ε) - (outside : ℝ))
    (hdrop : ∀ earlier ∈ history,
      earlier - 6 ≤ V / (10 + 6 * ε) - (outside : ℝ)) :
    (10 + 6 * ε) * ((outside : ℝ) + (promotionCount history : ℝ) - 6) ≤ V := by
  have hp := promotionCount_bounded_drop history
    (V / (10 + 6 * ε) - (outside : ℝ)) 6 hinit hdrop
  have ht : 0 < 10 + 6 * ε := by linarith [hε.1]
  have hnorm : (outside : ℝ) + (promotionCount history : ℝ) - 6 ≤ V / (10 + 6 * ε) :=
    by linarith
  have hm := (le_div_iff₀ ht).mp hnorm
  nlinarith

end BinStretching
