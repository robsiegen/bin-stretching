module

public import BinStretching.OrderedPrefixBounds
public import BinStretching.QuotaGroups

@[expose] public section

namespace BinStretching.OrderedFirstFit

open scoped BigOperators

theorem Run.closed_volume {m k : ℕ} {capacity upper released : Fin m → ℝ}
    {s : State m} (h : Run 1 capacity upper s)
    (hc : ∀ i, 0 ≤ capacity i) (hu : ∀ i, 0 ≤ upper i)
    (hcount : ∀ i, (k : ℝ) * upper i ≤ capacity i)
    (hr : ∀ i, 0 ≤ released i) (lower : ℝ) (hl : 0 ≤ lower)
    (hsize : ∀ i, ∀ x ∈ s.own i, lower ≤ x) :
    ((k : ℝ) * lower) * ((s.opened - 1 : ℕ) : ℝ) ≤ volume released s := by
  let f := atNat (fun j => (s.bins j).sum + released j) 0
  have inv := h.mixed.invariants hc
  have hb (i : ℕ) (hi : i < s.opened - 1) : (k : ℝ) * lower ≤ f i := by
    have him : i < m := (show i < s.opened by omega).trans_le h.shape.1
    have count := h.previous_count (by decide) (fun _ => k) hu hcount ⟨i, him⟩ (by simp; omega)
    have count' : (k : ℝ) ≤ ((s.own ⟨i, him⟩).length : ℝ) := by exact_mod_cast count
    have own := list_length_mul_le_sum (s.own ⟨i, him⟩) lower (hsize _)
    have sub := (inv.2.2.1 ⟨i, him⟩).sum_le_sum (inv.2.1 _)
    simp only [f, atNat_lt _ _ i him]
    nlinarith [mul_le_mul_of_nonneg_right count' hl, hr ⟨i, him⟩]
  have hp := Finset.sum_le_sum (s := Finset.range (s.opened - 1))
    (f := fun _ => (k : ℝ) * lower) (g := f) (fun i hi => hb i (Finset.mem_range.mp hi))
  have hm : (∑ i ∈ Finset.range (s.opened - 1), f i) ≤ volume released s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
    intro i hi _
    have him : i < m := (Finset.mem_range.mp hi).trans_le h.shape.1
    simp only [f, atNat_lt _ _ i him]
    exact add_nonneg (List.sum_nonneg (inv.2.1 _)) (hr _)
  simpa [mul_comm] using hp.trans hm

theorem Run.secondSmall {m : ℕ} {ε : ℝ} (hε : Admissible ε)
    {capacity released : Fin m → ℝ} {s : State m}
    (h : Run 1 capacity (fun _ => 5 + 3 * ε) s)
    (hc : ∀ i, 10 + 6 * ε ≤ capacity i) (hr : ∀ i, 0 ≤ released i)
    (hsize : ∀ i, ∀ x ∈ s.own i, (9 - ε) / 2 ≤ x) :
    (9 - ε) * ((s.opened - 1 : ℕ) : ℝ) ≤ volume released s := by
  have hp := h.closed_volume (k := 2)
    (fun i => by linarith [hc i, hε.1]) (fun _ => by linarith [hε.1])
    (fun i => by norm_num; linarith [hc i]) hr ((9 - ε) / 2)
    (by linarith [hε.2]) hsize
  norm_num only [Nat.cast_ofNat] at hp
  convert hp using 1; ring

theorem Run.easy {m : ℕ} {ε : ℝ} (hε : Admissible ε)
    {capacity released : Fin m → ℝ} {s : State m}
    (h : Run 1 capacity (fun _ => 6 + 2 * ε) s)
    (hc : ∀ i, 12 + 4 * ε ≤ capacity i) (hr : ∀ i, 0 ≤ released i)
    (hsize : ∀ i, ∀ x ∈ s.own i, 5 + 3 * ε ≤ x) :
    (9 - ε) * ((s.opened - 1 : ℕ) : ℝ) ≤ volume released s := by
  have hp := h.closed_volume (k := 2)
    (fun i => by linarith [hc i, hε.1]) (fun _ => by linarith [hε.1])
    (fun i => by norm_num; linarith [hc i]) hr (5 + 3 * ε)
    (by linarith [hε.1]) hsize
  norm_num only [Nat.cast_ofNat] at hp
  have hn : (0 : ℝ) ≤ ((s.opened - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [hε.1]

theorem Run.opened_volume {m keep : ℕ} {capacity upper released : Fin m → ℝ}
    {s : State m} (h : Run keep capacity upper s)
    (hc : ∀ i, 0 ≤ capacity i) (hr : ∀ i, 0 ≤ released i)
    (lower : ℝ) (hsize : ∀ i, ∀ x ∈ s.own i, lower ≤ x) :
    lower * (s.opened : ℝ) ≤ volume released s := by
  have inv := h.mixed.invariants hc
  have hp := Finset.sum_le_sum (s := Finset.range s.opened)
    (f := fun _ => lower) (g := atNat (fun j => (s.bins j).sum + released j) 0) (fun i hi => by
      have hv := Finset.mem_range.mp hi
      have him : i < m := hv.trans_le h.shape.1
      have hne := h.shape.2.2.1 ⟨i, him⟩ hv
      obtain ⟨x, hx⟩ : ∃ x, x ∈ s.own ⟨i, him⟩ := by
        cases he : s.own ⟨i, him⟩ with
        | nil => exact False.elim (hne he)
        | cons x xs => exact ⟨x, by simp⟩
      have hxb := (inv.2.2.1 _).subset hx
      have hs := List.single_le_sum (inv.2.1 ⟨i, him⟩) x hxb
      rw [atNat_lt _ _ i him]
      linarith [hsize _ x hx, hr ⟨i, him⟩])
  simpa [volume, mul_comm] using hp

theorem Run.stageOneLarge {m : ℕ} {ε : ℝ} (hε : Admissible ε)
    {capacity released : Fin m → ℝ} {s : State m}
    (h : Run 1 capacity (fun _ => 9 - ε) s)
    (hc : ∀ i, 0 ≤ capacity i) (hr : ∀ i, 0 ≤ released i)
    (hsize : ∀ i, ∀ x ∈ s.own i, 6 + 2 * ε ≤ x) :
    (9 - ε) * ((s.opened - 1 : ℕ) : ℝ) ≤ volume released s + 3 * (s.opened : ℝ) := by
  have hp := h.opened_volume hc hr (6 + 2 * ε) hsize
  have hn : ((s.opened - 1 : ℕ) : ℝ) ≤ (s.opened : ℝ) := by exact_mod_cast Nat.sub_le s.opened 1
  have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ 9 - ε by linarith [hε.2])
  nlinarith [hε.1, (Nat.cast_nonneg s.opened : (0 : ℝ) ≤ s.opened)]

end BinStretching.OrderedFirstFit
