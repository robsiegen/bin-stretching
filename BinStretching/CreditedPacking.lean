module

public import BinStretching.FillUpLedger
public import BinStretching.FirstFitContinuation

/-!
# Physical insertions and one-time release of ignored volume

Each bin has a list of newly packed items and its remaining ignored
initial volume. Inserting an item releases that bin's remaining ignored
volume and sets it to zero. This connects actual item insertions to the
volume ledger, without allowing repeated credit for the same initial
volume. Bin choice and availability remain the controller's responsibility.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

theorem sum_update_value {m : ℕ} (f : Fin m → ℝ) (j : Fin m) (x : ℝ) :
    (∑ i, Function.update f j x i) = (∑ i, f i) - f j + x := by
  classical
  have he : Function.update f j x = fun i => f i + if i = j then x - f j else 0 := by
    funext i
    by_cases hi : i = j
    · subst i
      simp
    · simp [hi]
  rw [he, Finset.sum_add_distrib]
  simp
  ring

namespace CreditedPacking

structure State (m : ℕ) where
  bins : Fin m → List ℝ
  ignored : Fin m → ℝ
  Φ : ℝ
  V : ℝ

noncomputable def put {m : ℕ} (s : State m) (j : Fin m) (x : ℝ) : State m :=
  ⟨Function.update s.bins j (x :: s.bins j), Function.update s.ignored j 0,
    s.Φ - x, s.V + x + s.ignored j⟩

noncomputable def ledger {m : ℕ} (s : State m) : FillUpLedger :=
  ⟨s.Φ, ∑ i, s.ignored i, s.V⟩

/-- Inputs are recorded in reverse arrival order. Initial loads and
capacities are fixed physical values, separate from ignored credit. -/
inductive Run {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ : ℝ) :
    List ℝ → State m → Prop
  | empty : Run initial capacity ignored initialΦ [] ⟨fun _ => [], ignored, initialΦ, 0⟩
  | pack {xs s} (previous : Run initial capacity ignored initialΦ xs s)
      (j : Fin m) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ s.Φ)
      (fits : initial j + (s.bins j).sum + x ≤ capacity j) :
      Run initial capacity ignored initialΦ (x :: xs) (put s j x)

theorem Run.ignored_nonneg {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ xs s) (hi : ∀ i, 0 ≤ ignored i) :
    ∀ i, 0 ≤ s.ignored i := by
  induction h with
  | empty => exact hi
  | @pack xs s previous j x _ _ _ ih =>
    intro i
    change 0 ≤ Function.update s.ignored j (0 : ℝ) i
    by_cases he : i = j
    · subst i
      simp
    · rw [Function.update_of_ne he]
      exact ih i

/-- An initial credit survives exactly while its bin has received no
fill-up item. A zero-sized item still uses the bin and releases it once. -/
theorem Run.ignored_eq {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ xs s) :
    ∀ i, s.ignored i = if s.bins i = [] then ignored i else 0 := by
  classical
  induction h with
  | empty => simp
  | @pack xs s previous j x _ _ _ ih =>
    intro i
    change Function.update s.ignored j 0 i =
      if Function.update s.bins j (x :: s.bins j) i = [] then ignored i else 0
    by_cases he : i = j
    · subst i
      simp
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact ih i

theorem Run.capacity {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ xs s) (hc : ∀ i, initial i ≤ capacity i) :
    ∀ i, initial i + (s.bins i).sum ≤ capacity i := by
  induction h with
  | empty => simpa using hc
  | @pack xs s previous j x _ _ hfit ih =>
    intro i
    change initial i + (Function.update s.bins j (x :: s.bins j) i).sum ≤ capacity i
    by_cases he : i = j
    · subst i
      simp only [Function.update_self, List.sum_cons]
      linarith
    · rw [Function.update_of_ne he]
      exact ih i

theorem Run.volume {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ xs s) :
    (∑ i, (s.bins i).sum) = xs.sum := by
  induction h with
  | empty => simp
  | @pack xs s previous j x _ _ _ ih =>
    change (∑ i, (Function.update s.bins j (x :: s.bins j) i).sum) = (x :: xs).sum
    rw [sum_insert_measure List.sum _ j x x (List.sum_cons ..), ih, List.sum_cons]

theorem Run.remaining_volume {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ xs s) : s.Φ = initialΦ - xs.sum := by
  induction h with
  | empty => simp
  | pack _ _ x _ _ _ ih =>
    change _ - x = initialΦ - (x :: _).sum
    rw [ih, List.sum_cons]
    ring

/-- Every physical insertion is a ledger new-item step followed by the
release of exactly that bin's outstanding ignored volume. -/
theorem Run.ledger {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ xs s) (hi : ∀ i, 0 ≤ ignored i) :
    FillUpLedger.Reachable initialΦ (∑ i, ignored i) (ledger s) := by
  induction h with
  | empty => exact FillUpLedger.Reachable.initial
  | @pack xs s previous j x hx hwithin hfit ih =>
    have hnonneg := previous.ignored_nonneg hi
    have hle : s.ignored j ≤ ∑ i, s.ignored i :=
      Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j)
    have hnew := FillUpLedger.Reachable.next ih
      (FillUpLedger.Step.newItem (CreditedPacking.ledger s) x hx hwithin)
    have hrelease := FillUpLedger.Reachable.next hnew
      (FillUpLedger.Step.release _ (s.ignored j) (hnonneg j) hle)
    have he : CreditedPacking.ledger (put s j x) =
        ⟨s.Φ - x, (∑ i, s.ignored i) - s.ignored j, s.V + x + s.ignored j⟩ := by
      simp [CreditedPacking.ledger, put, sum_update_value]
    rw [he]
    exact hrelease

theorem Run.credited_volume {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ xs s) (hi : ∀ i, 0 ≤ ignored i) :
    s.V = xs.sum + (∑ i, ignored i) - ∑ i, s.ignored i := by
  have hb := (h.ledger hi).balance
  change s.Φ + (∑ i, s.ignored i) + s.V = initialΦ + ∑ i, ignored i at hb
  have hp := h.remaining_volume
  linarith

noncomputable def binCredit {m : ℕ} (initialIgnored : Fin m → ℝ)
    (s : State m) (i : Fin m) : ℝ :=
  (s.bins i).sum + initialIgnored i - s.ignored i

/-- Per-bin credited volume is monotone under every physical insertion. -/
theorem binCredit_put {m : ℕ} (initialIgnored : Fin m → ℝ) (s : State m)
    (j : Fin m) (x : ℝ) (hx : 0 ≤ x) (hi : 0 ≤ s.ignored j) :
    ∀ i, binCredit initialIgnored s i ≤ binCredit initialIgnored (put s j x) i := by
  intro i
  by_cases he : i = j
  · subst i
    simp only [binCredit, put, Function.update_self, List.sum_cons]
    linarith
  · simp [binCredit, put, Function.update_of_ne he]

/-- The physical per-bin accounts sum to the same V as the ledger. -/
theorem Run.binCredit_sum {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ xs s) (hi : ∀ i, 0 ≤ ignored i) :
    (∑ i, binCredit ignored s i) = s.V := by
  simp only [binCredit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h.volume, h.credited_volume hi]

theorem Run.untouched_credit {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ xs s) (i : Fin m)
    (he : s.bins i = []) : binCredit ignored s i = 0 := by
  simp [binCredit, he, h.ignored_eq i]

end CreditedPacking

end BinStretching
