module

public import BinStretching.OrderedPrefixBounds

/-!
# Quarter-minus groups, including incomplete groups

The fourth bin's item count follows from the actual opening/rejection
history. Its threshold may decrease between stages. Whole groups and the
unfinished final group use disjoint bins, including the last active bin.
-/

@[expose] public section

namespace BinStretching.OrderedFirstFit

open scoped BigOperators

theorem Run.quarterMinus {m : ℕ} {ε : ℝ} (hε : Admissible ε)
    {capacity upper released : Fin m → ℝ} {s : State m}
    (h : Run 1 capacity upper s) (hc : ∀ i, 0 ≤ capacity i)
    (hu : ∀ i, 0 ≤ upper i) (hupper : ∀ i, upper i ≤ (9 - ε) / 2)
    (hr : ∀ i, 0 ≤ released i)
    (hbase : ∀ i, i.val % 4 < 3 → 12 + 4 * ε ≤ capacity i + released i)
    (hlow : ∀ i, i.val % 4 = 3 → 3 * upper i ≤ capacity i) :
    (9 - ε) * ((s.opened - 1 : ℕ) : ℝ) ≤ volume released s := by
  by_cases hz : s.opened = 0
  · simpa only [hz, Nat.zero_sub, Nat.cast_zero, mul_zero] using h.volume_nonneg hc hr
  let c := atNat capacity 0
  let l := atNat (fun i => (s.bins i).sum) 0
  let r := atNat released 0
  let w := atNat s.own []
  let f := fun i => l i + r i
  have inv := h.mixed.invariants hc
  have hi {i : ℕ} (hv : i < s.opened) : i < m := hv.trans_le h.shape.1
  have nonneg (i : ℕ) : 0 ≤ l i ∧ 0 ≤ r i := by
    dsimp [l, r, atNat]
    split_ifs with him
    · exact ⟨List.sum_nonneg (inv.2.1 _), hr _⟩
    · simp
  have load_le (i : ℕ) (hv : i < s.opened) : l i ≤ c i := by
    simpa [l, c, atNat, hi hv] using inv.1 ⟨i, hi hv⟩
  have own_le (i : ℕ) (hv : i < s.opened) : (w i).sum ≤ l i := by
    simpa [l, w, atNat, hi hv] using
      (inv.2.2.1 ⟨i, hi hv⟩).sum_le_sum (inv.2.1 ⟨i, hi hv⟩)
  have own_nonneg (i : ℕ) (hv : i < s.opened) : ∀ x ∈ w i, 0 ≤ x := by
    intro x hx
    simp only [w, atNat_lt _ _ i (hi hv)] at hx
    exact inv.2.1 _ _ ((inv.2.2.1 _).subset hx)
  have reject (i j : ℕ) (hij : i < j) (hj : j < s.opened) :
      ∀ x ∈ w j, c i < l i + x := by
    intro x hx
    have him := hi (hij.trans hj)
    have hjm := hi hj
    simp only [w, atNat_lt _ _ j hjm] at hx
    simpa [c, l, atNat, him] using inv.2.2.2 ⟨i, him⟩ ⟨j, hjm⟩ hij x hx
  have base (i : ℕ) (hv : i < s.opened) (hmod : i % 4 < 3) :
      12 + 4 * ε ≤ c i + r i := by
    simpa [c, r, atNat, hi hv] using hbase ⟨i, hi hv⟩ hmod
  have count (i : ℕ) (hv : i + 1 < s.opened) (hmod : i % 4 = 3) :
      3 ≤ (w i).length := by
    have him := hi (show i < s.opened by omega)
    have hp := h.previous_count (by decide) (fun j => if j.val % 4 = 3 then 3 else 0) hu
      (fun j => by
        split_ifs with he
        · simpa using hlow j he
        · simpa using hc j) ⟨i, him⟩ hv
    simpa [w, atNat, him, hmod] using hp
  have block (g : ℕ) (hg : 4 * (g + 1) < s.opened) :
      4 * (9 - ε) ≤ ∑ i ∈ Finset.range 4, f (4 * g + i) := by
    have last : 4 * g + 3 < s.opened := by omega
    have hp := firstFit_block_bound
      (fun i : Fin 3 => c (4 * g + i)) (fun i : Fin 3 => l (4 * g + i))
      (fun j : Fin (w (4 * g + 3)).length => (w (4 * g + 3)).get j)
      (fun i => load_le _ (by have := i.isLt; omega))
      (fun j => own_nonneg _ last _ (List.get_mem _ _))
      (by simpa using count (4 * g + 3) (by omega) (by omega))
      (fun i j => reject _ _ (by have := i.isLt; omega) last _ (List.get_mem _ _))
    have hs : (∑ j : Fin (w (4 * g + 3)).length, (w (4 * g + 3)).get j) = (w (4 * g + 3)).sum := by
      rw [← List.sum_ofFn, List.ofFn_get]
    rw [hs] at hp
    have hb := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
      (f := fun (_ : Fin 3) => 12 + 4 * ε) (g := fun (i : Fin 3) => c (4 * g + i) + r (4 * g + i))
      (fun i _ => base _ (by have := i.isLt; omega) (by have := i.isLt; omega))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hb
    norm_num only [Nat.cast_ofNat] at hb
    have hw := own_le _ last
    have hrLast := (nonneg (4 * g + 3)).2
    rw [show 4 = 3 + 1 from rfl, Finset.sum_range_succ]
    simp only [f, Finset.sum_add_distrib]
    rw [Finset.sum_range, Finset.sum_range]
    nlinarith [hε.1]
  have blocks (q : ℕ) (hq : 4 * q < s.opened) :
      (9 - ε) * ((4 * q : ℕ) : ℝ) ≤ ∑ i ∈ Finset.range (4 * q), f i := by
    induction q with
    | zero => simp
    | succ q ih =>
      have prev := ih (by omega)
      have last := block q (by omega)
      rw [show 4 * (q + 1) = 4 * q + 4 by omega, Finset.sum_range_add]
      push_cast at prev ⊢
      nlinarith
  let q := (s.opened - 1) / 4
  let k := (s.opened - 1) % 4
  have hk : k ≤ 3 := by dsimp [k]; omega
  have split : s.opened = 4 * q + k + 1 := by
    dsimp [q, k]
    omega
  have last : 4 * q + k < s.opened := by omega
  have hne : w (4 * q + k) ≠ [] := by
    simpa [w, atNat, hi last] using h.shape.2.2.1 ⟨4 * q + k, hi last⟩ last
  obtain ⟨x, hx⟩ : ∃ x, x ∈ w (4 * q + k) := by
    cases he : w (4 * q + k) with
    | nil => exact False.elim (hne he)
    | cons x xs => exact ⟨x, by simp⟩
  have hx₀ := own_nonneg _ last x hx
  have hxupper : x ≤ (9 - ε) / 2 := by
    have hx' : x ∈ s.own ⟨4 * q + k, hi last⟩ := by simpa [w, atNat, hi last] using hx
    exact (h.shape.2.2.2.2 _ x hx').trans (hupper _)
  have hpartial := quarterMinus_incomplete_prefix hk hε
    (fun i : Fin k => c (4 * q + i)) (fun i : Fin k => l (4 * q + i))
    (fun i : Fin k => r (4 * q + i)) x hx₀ hxupper
    (fun i => base _ (by have := i.isLt; omega) (by have := i.isLt; omega))
    (fun i => reject _ _ (by have := i.isLt; omega) last x hx)
  have hxload : x ≤ l (4 * q + k) :=
    (List.single_le_sum (own_nonneg _ last) x hx).trans (own_le _ last)
  have tailBound : (9 - ε) * (k : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), f (4 * q + i) := by
    rw [Finset.sum_range_succ]
    simp only [f, Finset.sum_add_distrib]
    rw [Finset.sum_range, Finset.sum_range]
    linarith [(nonneg (4 * q + k)).2]
  have full := blocks q (by omega)
  have hv : volume released s = ∑ i ∈ Finset.range s.opened, f i := by
    apply Finset.sum_congr rfl
    intro i hv
    simp [f, l, r, atNat, hi (Finset.mem_range.mp hv)]
  rw [hv, split, show 4 * q + k + 1 = 4 * q + (k + 1) by omega, Finset.sum_range_add]
  have hzcast : ((s.opened - 1 : ℕ) : ℝ) = ((4 * q : ℕ) : ℝ) + (k : ℝ) := by
    exact_mod_cast (show s.opened - 1 = 4 * q + k by omega)
  have hzcast' : ((4 * q + (k + 1) - 1 : ℕ) : ℝ) = ((4 * q : ℕ) : ℝ) + (k : ℝ) := by
    push_cast
    norm_num
  rw [hzcast']
  nlinarith

end BinStretching.OrderedFirstFit
