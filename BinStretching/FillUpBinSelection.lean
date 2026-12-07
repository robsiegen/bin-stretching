module

public import BinStretching.FillUpTypes
public import BinStretching.RuleOneSelection

/-! # Finite bin searches in the fill-up packing order

Physical bin indices are in the fixed packing order. Special and ordinary
outside bins are selected from the left; eligible low bins from the right.
The initial class labels and marks never change when a bin is packed.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

noncomputable def first {m : ℕ} (bins : Finset (Fin m)) : Option (Fin m) :=
  if h : bins.Nonempty then some (bins.min' h) else none

noncomputable def last {m : ℕ} (bins : Finset (Fin m)) : Option (Fin m) :=
  if h : bins.Nonempty then some (bins.max' h) else none

theorem first_spec {m : ℕ} (bins : Finset (Fin m)) (b : Fin m) :
    first bins = some b ↔ b ∈ bins ∧ ∀ c ∈ bins, b ≤ c := by
  classical
  unfold first
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Finset.min'_mem _ h, fun c hc => Finset.min'_le _ c hc⟩
    · rintro ⟨hb, least⟩
      exact le_antisymm (Finset.min'_le _ b hb) (least _ (Finset.min'_mem _ h))
  · simp only [false_iff, not_and]
    exact fun hb => False.elim (h ⟨b, hb⟩)

theorem last_spec {m : ℕ} (bins : Finset (Fin m)) (b : Fin m) :
    last bins = some b ↔ b ∈ bins ∧ ∀ c ∈ bins, c ≤ b := by
  classical
  unfold last
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Finset.max'_mem _ h, fun c hc => Finset.le_max' _ c hc⟩
    · rintro ⟨hb, greatest⟩
      exact le_antisymm (greatest _ (Finset.max'_mem _ h)) (Finset.le_max' _ b hb)
  · simp only [false_iff, not_and]
    exact fun hb => False.elim (h ⟨b, hb⟩)

@[simp] theorem first_none {m : ℕ} (bins : Finset (Fin m)) : first bins = none ↔ bins = ∅ := by
  classical
  simp [first, Finset.not_nonempty_iff_eq_empty]

@[simp] theorem last_none {m : ℕ} (bins : Finset (Fin m)) : last bins = none ↔ bins = ∅ := by
  classical
  simp [last, Finset.not_nonempty_iff_eq_empty]

structure Classes (m : ℕ) where
  pairs : Finset (Fin m)
  lowKinds : Finset (Fin m)
  empty : Finset (Fin m)
  marked : Finset (Fin m)
  accounting : Fin m → ℝ
  betaInitial : ℝ

def fresh {m : ℕ} (pool : BinPool.State m) : Finset (Fin m) := pool.unused \ pool.touched

def special {m : ℕ} (pool : BinPool.State m) : Finset (Fin m) := pool.special \ pool.touched

def outside {m : ℕ} (pool : BinPool.State m) : Finset (Fin m) := fresh pool \ pool.special

def Classes.emptyOutside {m : ℕ} (c : Classes m) (pool : BinPool.State m) : Finset (Fin m) :=
  outside pool ∩ c.empty

def Classes.easySpecial {m : ℕ} (c : Classes m) (pool : BinPool.State m) : Finset (Fin m) :=
  special pool \ c.pairs

def Classes.easyOutside {m : ℕ} (c : Classes m) (pool : BinPool.State m) : Finset (Fin m) :=
  outside pool \ (c.pairs ∪ c.empty)

noncomputable def Classes.low {m : ℕ} (c : Classes m) (ε : ℝ)
    (stage : FillUpStages.Stage) (pool : BinPool.State m) : Finset (Fin m) := by
  classical
  exact (outside pool ∩ c.lowKinds).filter fun b =>
    c.accounting b ≤ beta ε c.betaInitial stage ∧
      (b ∈ c.marked ∨ (stage = .three ∨ stage = .four) ∧ c.betaInitial ≤ (9 - ε) / 2)

noncomputable def Classes.chooseEasy {m : ℕ} (c : Classes m) (pool : BinPool.State m) : Option (Fin m) :=
  (first (c.easySpecial pool)).orElse fun _ =>
    (first (c.easyOutside pool)).orElse fun _ => first (c.emptyOutside pool)

def Classes.EasyChoice {m : ℕ} (c : Classes m) (pool : BinPool.State m) (b : Fin m) : Prop :=
  (b ∈ c.easySpecial pool ∧ ∀ a ∈ c.easySpecial pool, b ≤ a) ∨
  c.easySpecial pool = ∅ ∧
    ((b ∈ c.easyOutside pool ∧ ∀ a ∈ c.easyOutside pool, b ≤ a) ∨
    c.easyOutside pool = ∅ ∧ b ∈ c.emptyOutside pool ∧ ∀ a ∈ c.emptyOutside pool, b ≤ a)

theorem Classes.chooseEasy_spec {m : ℕ} (c : Classes m) (pool : BinPool.State m) (b : Fin m) :
    c.chooseEasy pool = some b ↔ c.EasyChoice pool b := by
  classical
  unfold chooseEasy EasyChoice
  cases h1 : first (c.easySpecial pool) with
  | some a =>
    have ha := (first_spec _ a).mp h1
    have hn : c.easySpecial pool ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨a, ha.1⟩
    simp only [Option.orElse_some, Option.some.injEq, hn, false_and, or_false]
    constructor
    · rintro rfl; exact ha
    · intro hb
      exact le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)
  | none =>
    have he := (first_none _).mp h1
    simp only [he, Finset.notMem_empty, false_and, true_and, false_or, Option.orElse_none]
    cases h2 : first (c.easyOutside pool) with
    | some a =>
      have ha := (first_spec _ a).mp h2
      have hn : c.easyOutside pool ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨a, ha.1⟩
      simp only [Option.orElse_some, Option.some.injEq, hn, false_and, or_false]
      constructor
      · rintro rfl; exact ha
      · intro hb
        exact le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)
    | none =>
      have he2 := (first_none _).mp h2
      simp only [he2, Finset.notMem_empty, false_and, true_and, false_or, Option.orElse_none]
      exact first_spec _ _

theorem Classes.low_spec {m : ℕ} (c : Classes m) (ε : ℝ)
    (stage : FillUpStages.Stage) (pool : BinPool.State m) (b : Fin m) :
    b ∈ c.low ε stage pool ↔
      b ∈ pool.unused ∧ b ∉ pool.touched ∧ b ∉ pool.special ∧ b ∈ c.lowKinds ∧
      c.accounting b ≤ beta ε c.betaInitial stage ∧
      (b ∈ c.marked ∨ (stage = .three ∨ stage = .four) ∧ c.betaInitial ≤ (9 - ε) / 2) := by
  classical
  simp only [low, outside, fresh, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
  tauto


end BinStretching.FillUpPolicy
