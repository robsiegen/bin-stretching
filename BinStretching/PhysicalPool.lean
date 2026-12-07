module

public import BinStretching.PackingIntervals
public import BinStretching.BinPoolHistory

/-!
# Physical packing with the unused-bin pool

Packing an item updates its physical list, its one-time volume credit,
and the pool's touched set together. Administrative pool updates leave
physical contents and touch status unchanged. This establishes that
half-full bins are exactly the touched bins still unused, and that
removal counters count actual distinct bins along physical executions.

TrackedBins connects this state to the bounded open-bin table, and
FillUpExecution combines its operations. The full per-type choice policy
and partial Stage-1 credit releases remain separate obligations.
-/

@[expose] public section

namespace BinStretching.PhysicalPool

structure State (m : ℕ) where
  packing : CreditedPacking.State m
  pool : BinPool.State m

def initial {m : ℕ} (unused special : Finset (Fin m))
    (ignored : Fin m → ℝ) (initialΦ : ℝ) : State m :=
  ⟨⟨fun _ => [], ignored, initialΦ, 0⟩, BinPool.initial unused special⟩

inductive Step {m : ℕ} (initial capacity : Fin m → ℝ) : State m → List ℝ → State m → Prop
  | pack (s : State m) (b : Fin m) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ s.packing.Φ)
      (fits : initial b + (s.packing.bins b).sum + x ≤ capacity b) :
      Step initial capacity s [x] ⟨CreditedPacking.put s.packing b x, BinPool.touch s.pool b⟩
  | administrative (s : State m) (next : BinPool.State m) (step : BinPool.Step s.pool next)
      (untouched : next.touched = s.pool.touched) :
      Step initial capacity s [] ⟨s.packing, next⟩

inductive Run {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ : ℝ)
    (unused special : Finset (Fin m)) : List ℝ → State m → Prop
  | initial : Run initial capacity ignored initialΦ unused special []
      (PhysicalPool.initial unused special ignored initialΦ)
  | step {xs items s t} (previous : Run initial capacity ignored initialΦ unused special xs s)
      (next : Step initial capacity s items t) :
      Run initial capacity ignored initialΦ unused special (items ++ xs) t

theorem Step.pool_step {m : ℕ} {initial capacity : Fin m → ℝ}
    {s t : State m} {items : List ℝ} (h : Step initial capacity s items t) :
    BinPool.Step s.pool t.pool := by
  cases h with
  | pack b x hx hw hf => exact BinPool.Step.touch s.pool b
  | administrative next step ht => exact step

theorem Step.packing_run {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {xs items : List ℝ} {s t : State m}
    (h : Step initial capacity s items t)
    (hr : CreditedPacking.Run initial capacity ignored initialΦ xs s.packing) :
    CreditedPacking.Run initial capacity ignored initialΦ (items ++ xs) t.packing := by
  cases h with
  | pack b x hx hw hf => exact CreditedPacking.Run.pack hr b x hx hw hf
  | administrative => exact hr

def Touched {m : ℕ} (s : State m) : Prop :=
  ∀ i, i ∈ s.pool.touched ↔ s.packing.bins i ≠ []

theorem Step.touched {m : ℕ} {initial capacity : Fin m → ℝ}
    {s t : State m} {items : List ℝ} (h : Step initial capacity s items t)
    (ht : Touched s) : Touched t := by
  cases h with
  | pack b x hx hw hf =>
    intro i
    by_cases he : i = b
    · subst i
      simp [CreditedPacking.put, BinPool.touch]
    · simpa only [CreditedPacking.put, BinPool.touch, Function.update_of_ne he,
        Finset.mem_insert, he, false_or] using ht i
  | administrative next step htouch =>
    intro i
    change i ∈ next.touched ↔ s.packing.bins i ≠ []
    rw [htouch]
    exact ht i

theorem Run.components {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {unused special : Finset (Fin m)} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ unused special xs s) :
    CreditedPacking.Run initial capacity ignored initialΦ xs s.packing ∧
      BinPool.Reachable unused special s.pool ∧ Touched s := by
  induction h with
  | initial =>
    exact ⟨CreditedPacking.Run.empty, BinPool.Reachable.initial, by simp [Touched, PhysicalPool.initial, BinPool.initial]⟩
  | step previous step ih =>
    exact ⟨step.packing_run ih.1, BinPool.Reachable.step ih.2.1 step.pool_step, step.touched ih.2.2⟩

def halfFull {m : ℕ} (s : State m) : Finset (Fin m) := s.pool.unused ∩ s.pool.touched

theorem Run.half_full_iff {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {unused special : Finset (Fin m)} {xs : List ℝ} {s : State m}
    (h : Run initial capacity ignored initialΦ unused special xs s) (i : Fin m) :
    i ∈ halfFull s ↔ i ∈ s.pool.unused ∧ s.packing.bins i ≠ [] := by
  simp only [halfFull, Finset.mem_inter, h.components.2.2 i]

inductive Steps {m : ℕ} (initial capacity : Fin m → ℝ) : State m → State m → Prop
  | refl (s : State m) : Steps initial capacity s s
  | next {s t u items} : Steps initial capacity s t → Step initial capacity t items u →
      Steps initial capacity s u

theorem Steps.trans {m : ℕ} {initial capacity : Fin m → ℝ}
    {s t u : State m} (h : Steps initial capacity s t) (h' : Steps initial capacity t u) :
    Steps initial capacity s u := by
  induction h' with
  | refl => exact h
  | next previous step ih => exact Steps.next ih step

theorem Steps.pool_steps {m : ℕ} {initial capacity : Fin m → ℝ}
    {s t : State m} (h : Steps initial capacity s t) : BinPool.Steps s.pool t.pool := by
  induction h with
  | refl => exact BinPool.Steps.refl _
  | next previous step ih => exact BinPool.Steps.next ih step.pool_step

theorem Steps.packing_steps {m : ℕ} {initial capacity : Fin m → ℝ}
    {s t : State m} (h : Steps initial capacity s t) :
    CreditedPacking.Steps initial capacity s.packing t.packing := by
  induction h with
  | refl => exact CreditedPacking.Steps.refl _
  | next previous step ih =>
    cases step with
    | pack b x hx hw hf => exact CreditedPacking.Steps.pack ih b x hx hw hf
    | administrative => exact ih

/-- Neither monotone volume, the counter difference, nor zero initial
credit for newly used bins is assumed: all three come from the physical
run. Only the half-full/forced exception sets and completed quotas remain. -/
theorem Steps.outside_score_drop {m : ℕ} {initial capacity ignored : Fin m → ℝ}
    {initialΦ : ℝ} {unused special : Finset (Fin m)} {xs : List ℝ} {s t : State m}
    (h : Steps initial capacity s t) (hs : Run initial capacity ignored initialΦ unused special xs s)
    (hi : ∀ i, 0 ≤ ignored i) {ε : ℝ} (hε : Admissible ε)
    (half forced : Finset (Fin m)) (hh : half.card ≤ 5) (hf : forced.card ≤ 1)
    (hhalf : ∀ i ∈ t.pool.closedOutside \ s.pool.closedOutside,
      i ∈ halfFull s → i ∈ half)
    (hfull : ∀ i ∈ t.pool.closedOutside \ s.pool.closedOutside, i ∉ forced →
      10 + 6 * ε ≤ (t.packing.bins i).sum) :
    s.packing.V / (10 + 6 * ε) - (s.pool.removedOutside : ℝ) - 6 ≤
      t.packing.V / (10 + 6 * ε) - (t.pool.removedOutside : ℝ) := by
  apply h.packing_steps.outside_score_drop hs.components.1 hi hε
    (t.pool.closedOutside \ s.pool.closedOutside) half forced hh hf ?_ hfull
    s.pool.removedOutside t.pool.removedOutside (h.pool_steps.outside_count hs.components.2.1)
  intro i hir hih
  by_contra hn
  have hu := h.pool_steps.new_outside_subset hir
  have hhf := (hs.half_full_iff i).mpr ⟨hu, hn⟩
  exact hih (hhalf i hir hhf)

end BinStretching.PhysicalPool
