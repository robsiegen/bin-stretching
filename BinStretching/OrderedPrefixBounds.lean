module

public import BinStretching.OrderedFirstFit
public import BinStretching.FirstFitLowerCapacity

/-! Volume bounds derived from the ordered, mixed First Fit execution. -/

@[expose] public section

namespace BinStretching.OrderedFirstFit

open scoped BigOperators

def atNat {α : Type*} {m : ℕ} (f : Fin m → α) (fallback : α) (i : ℕ) : α :=
  if h : i < m then f ⟨i, h⟩ else fallback

@[simp] theorem atNat_lt {α : Type*} {m : ℕ} (f : Fin m → α) (d : α)
    (i : ℕ) (hi : i < m) : atNat f d i = f ⟨i, hi⟩ := by simp [atNat, hi]

noncomputable def volume {m : ℕ} (released : Fin m → ℝ) (s : State m) : ℝ :=
  ∑ i ∈ Finset.range s.opened, atNat (fun j => (s.bins j).sum + released j) 0 i

theorem Run.volume_nonneg {m keep : ℕ} {capacity upper released : Fin m → ℝ}
    {s : State m} (h : Run keep capacity upper s)
    (hc : ∀ i, 0 ≤ capacity i) (hr : ∀ i, 0 ≤ released i) : 0 ≤ volume released s := by
  apply Finset.sum_nonneg
  intro i hi
  have him : i < m := (Finset.mem_range.mp hi).trans_le h.shape.1
  rw [atNat_lt _ _ i him]
  exact add_nonneg (List.sum_nonneg ((h.mixed.invariants hc).2.1 _)) (hr _)

theorem Run.sorted_credit_lower {m keep k : ℕ} {capacity upper released : Fin m → ℝ}
    {s : State m} (h : Run keep capacity upper s) (hk : 1 ≤ keep)
    (hc : ∀ i, 0 ≤ capacity i) (hu : ∀ i, 0 ≤ upper i)
    (hcount : ∀ i, (k : ℝ) * upper i ≤ capacity i)
    (bound : Fin m → ℝ) (bounded : ∀ i, bound i ≤ capacity i)
    (hmono : Monotone bound) (hr : ∀ i, 0 ≤ released i)
    (base : ℝ) (hb : ∀ i, base ≤ bound i + released i) :
    (k : ℝ) / ((k : ℝ) + 1) * (base * ((s.opened - 2 : ℕ) : ℝ)) ≤ volume released s := by
  let c := atNat bound 0
  let l := atNat (fun i => (s.bins i).sum) 0
  let w := atNat s.own []
  let r := atNat released 0
  have inv := h.mixed.invariants hc
  have hi {i : ℕ} (hv : i < s.opened) : i < m := hv.trans_le h.shape.1
  have hl (i : ℕ) : 0 ≤ l i := by
    dsimp [l, atNat]
    split_ifs with him
    · exact List.sum_nonneg (inv.2.1 _)
    · rfl
  have hr' (i : ℕ) : 0 ≤ r i := by
    dsimp [r, atNat]
    split_ifs <;> simp_all
  have hp := mixed_sorted_unbounded k (s.opened - 1) c l w
    (fun i _ => hl i)

    (fun i hv => by
      have him := hi (show i < s.opened by omega)
      simpa [w, l, atNat, him] using
        (inv.2.2.1 ⟨i, him⟩).sum_le_sum (inv.2.1 ⟨i, him⟩))
    (fun i hv x hx => by
      have him := hi (show i < s.opened by omega)
      simp only [w, atNat_lt _ _ i him] at hx
      exact inv.2.1 _ _ ((inv.2.2.1 _).subset hx))
    (fun i j hij hj => by
      have hjm := hi (show j < s.opened by omega)
      have him : i < m := lt_of_le_of_lt hij hjm
      simpa [c, atNat, him, hjm] using hmono (show (⟨i, him⟩ : Fin m) ≤ ⟨j, hjm⟩ from hij))
    (fun i hv => by
      have him := hi (show i < s.opened by omega)
      simp only [w, atNat_lt _ _ i him]
      exact h.previous_count hk (fun _ => k) hu hcount ⟨i, him⟩ (by simp; omega))
    (fun i j hij hj x hx => by
      have hjm := hi (show j < s.opened by omega)
      have him : i < m := hij.trans hjm
      simp only [w, atNat_lt _ _ j hjm] at hx
      simpa [c, l, atNat, him] using (lt_of_le_of_lt (bounded ⟨i, him⟩) (inv.2.2.2 ⟨i, him⟩ ⟨j, hjm⟩ hij x hx)))
  have hsub : s.opened - 1 - 1 = s.opened - 2 := by omega
  rw [hsub] at hp
  have hb' : base * ((s.opened - 2 : ℕ) : ℝ) ≤
      (∑ i ∈ Finset.range (s.opened - 2), c i) + ∑ i ∈ Finset.range (s.opened - 2), r i := by
    have hh := Finset.sum_le_sum (s := Finset.range (s.opened - 2))
      (f := fun _ => base) (g := fun i => c i + r i) (fun i hv => by
        have him := hi (show i < s.opened by have := Finset.mem_range.mp hv; omega)
        simpa [c, r, atNat, him] using hb ⟨i, him⟩)
    simpa [Finset.sum_add_distrib, mul_comm] using hh
  have hln : (∑ i ∈ Finset.range (s.opened - 1), l i) ≤ ∑ i ∈ Finset.range s.opened, l i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hl i)
  have hrn : (∑ i ∈ Finset.range (s.opened - 2), r i) ≤ ∑ i ∈ Finset.range s.opened, r i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hr' i)
  have hfactor : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) ∧ (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).mpr; linarith
  have hm := mul_le_mul_of_nonneg_left hb' hfactor.1
  have hrsmall : 0 ≤ ∑ i ∈ Finset.range (s.opened - 2), r i := Finset.sum_nonneg (fun i _ => hr' i)
  have hv : volume released s = (∑ i ∈ Finset.range s.opened, l i) + ∑ i ∈ Finset.range s.opened, r i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hv
    have him := hi (Finset.mem_range.mp hv)
    simp [l, r, atNat, him]
  rw [hv]
  nlinarith [mul_le_mul_of_nonneg_right hfactor.2 hrsmall]

end BinStretching.OrderedFirstFit
