module

public import BinStretching.CreditedPacking
public import BinStretching.OutsideIntervals

/-!
# Volume bounds between physical packing states

An interval consists of actual insertions into the physical item lists.
Per-bin credit is monotone, the interval extends the recorded input, and
the sum of its credited increments is exactly the change in V. This
instantiates the outside-bin interval estimate with physical contents.
-/

@[expose] public section

namespace BinStretching.CreditedPacking

open scoped BigOperators

inductive Steps {m : ℕ} (initial capacity : Fin m → ℝ) : State m → State m → Prop
  | refl (s : State m) : Steps initial capacity s s
  | pack {s t} (previous : Steps initial capacity s t) (j : Fin m) (x : ℝ)
      (nonneg : 0 ≤ x) (within : x ≤ t.Φ)
      (fits : initial j + (t.bins j).sum + x ≤ capacity j) :
      Steps initial capacity s (put t j x)

theorem Steps.extend {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s t : State m}
    (h : Steps initial capacity s t) (hr : Run initial capacity ignored initialΦ xs s) :
    ∃ ys, Run initial capacity ignored initialΦ (ys ++ xs) t := by
  induction h with
  | refl => exact ⟨[], hr⟩
  | pack previous j x hx hw hf ih =>
    obtain ⟨ys, hy⟩ := ih
    exact ⟨x :: ys, Run.pack hy j x hx hw hf⟩

theorem Steps.ignored_nonneg {m : ℕ} {initial capacity : Fin m → ℝ}
    {s t : State m} (h : Steps initial capacity s t) (hi : ∀ i, 0 ≤ s.ignored i) :
    ∀ i, 0 ≤ t.ignored i := by
  induction h with
  | refl => exact hi
  | @pack u previous j x hx hw hf ih =>
    intro i
    change 0 ≤ Function.update u.ignored j (0 : ℝ) i
    by_cases he : i = j
    · subst i
      simp
    · rw [Function.update_of_ne he]
      exact ih i

theorem Steps.binCredit_mono {m : ℕ} {initial capacity : Fin m → ℝ}
    (ignored : Fin m → ℝ) {s t : State m} (h : Steps initial capacity s t)
    (hi : ∀ i, 0 ≤ s.ignored i) : ∀ i, binCredit ignored s i ≤ binCredit ignored t i := by
  induction h with
  | refl => intro i; exact le_refl _
  | @pack u previous j x hx hw hf ih =>
    intro i
    exact (ih i).trans (binCredit_put ignored u j x hx (previous.ignored_nonneg hi j) i)

theorem Run.binCredit_ge_load {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ xs s) (hi : ∀ i, 0 ≤ ignored i) (i : Fin m) :
    (s.bins i).sum ≤ binCredit ignored s i := by
  classical
  unfold binCredit
  rw [h.ignored_eq i]
  split_ifs <;> linarith [hi i]

/-- Physical intervals satisfy the six-unit drop bound. The remaining
premises concern which bins are removed and their completed quotas;
monotonicity and total-credit accounting follow from the execution. -/
theorem Steps.outside_score_drop {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s t : State m}
    (h : Steps initial capacity s t) (hr : Run initial capacity ignored initialΦ xs s)
    (hi : ∀ i, 0 ≤ ignored i) {ε : ℝ} (hε : Admissible ε)
    (removed half forced : Finset (Fin m)) (hh : half.card ≤ 5) (hf : forced.card ≤ 1)
    (hzero : ∀ i ∈ removed, i ∉ half → s.bins i = [])
    (hfull : ∀ i ∈ removed, i ∉ forced → 10 + 6 * ε ≤ (t.bins i).sum)
    (outsideBefore outsideAfter : ℕ) (hcount : outsideAfter = outsideBefore + removed.card) :
    s.V / (10 + 6 * ε) - (outsideBefore : ℝ) - 6 ≤
      t.V / (10 + 6 * ε) - (outsideAfter : ℝ) := by
  obtain ⟨ys, ht⟩ := h.extend hr
  apply outside_interval_score_drop hε removed half forced
    (binCredit ignored s) (binCredit ignored t) hh hf
    (h.binCredit_mono ignored (hr.ignored_nonneg hi))
    (fun i hir hih => hr.untouched_credit i (hzero i hir hih))
    (fun i hir hif => (hfull i hir hif).trans (ht.binCredit_ge_load hi i))
    s.V t.V outsideBefore outsideAfter hcount
  rw [hr.binCredit_sum hi, ht.binCredit_sum hi]

end BinStretching.CreditedPacking
