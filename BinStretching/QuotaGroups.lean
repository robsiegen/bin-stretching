module

public import BinStretching.GroupSchedule
public import BinStretching.FillUpPrefixes

/-!
# Item-by-item quota groups

This module couples the cumulative group order to packing into one open
bin. A bin is removed only after its quota is met; the item opening its
successor is counted immediately. Thus prefix volume is proved for the
actual list of inserted items, including incomplete groups. Physical bin
selection and availability are supplied by the controller.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

theorem list_length_mul_le_sum (xs : List ℝ) (lower : ℝ)
    (hx : ∀ x ∈ xs, lower ≤ x) : (xs.length : ℝ) * lower ≤ xs.sum := by
  have hs := finite_sum_ge (fun i : Fin xs.length => xs.get i) lower
    (fun i => hx _ (List.get_mem _ _))
  simpa only [← List.sum_ofFn, List.ofFn_get] using hs

namespace QuotaGroups

open GroupSchedule

structure State where
  schedule : GroupSchedule.State
  active : List ℝ
  closedVolume : ℝ

/-- Input is stored in reverse arrival order, which preserves its sum. -/
inductive Run (ρ : ℝ) (quota : Phase → ℕ) (lower : ℝ) : List ℝ → State → Prop
  | empty : Run ρ quota lower [] ⟨⟨0, 0, .special⟩, [], 0⟩
  | pack {xs s} (previous : Run ρ quota lower xs s) (x : ℝ)
      (hx : lower ≤ x) (hx₀ : 0 ≤ x)
      (room : s.active.length < quota s.schedule.phase) :
      Run ρ quota lower (x :: xs) { s with active := x :: s.active }
  | advance {xs s} (previous : Run ρ quota lower xs s) (next : GroupSchedule.State)
      (order : Step ρ s.schedule next)
      (full : s.active.length = quota s.schedule.phase)
      (x : ℝ) (hx : lower ≤ x) (hx₀ : 0 ≤ x) :
      Run ρ quota lower (x :: xs) ⟨next, [x], s.closedVolume + s.active.sum⟩

theorem Run.schedule {ρ lower : ℝ} {quota : Phase → ℕ} {xs : List ℝ} {s : State}
    (h : Run ρ quota lower xs s) : Reachable ρ s.schedule := by
  induction h with
  | empty => exact Reachable.initial
  | pack _ _ _ _ _ ih => exact ih
  | advance _ _ hs _ _ _ _ ih => exact Reachable.step ih hs

theorem Run.active_items {ρ lower : ℝ} {quota : Phase → ℕ} {xs : List ℝ} {s : State}
    (h : Run ρ quota lower xs s) : ∀ x ∈ s.active, lower ≤ x ∧ 0 ≤ x := by
  induction h with
  | empty => simp
  | pack _ x hx hx₀ _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hx, hx₀⟩
    · exact ih y hy
  | advance _ _ _ _ x hx hx₀ _ =>
    intro y hy
    have he : y = x := by simpa using hy
    subst y
    exact ⟨hx, hx₀⟩

theorem Run.active_quota {ρ lower : ℝ} {quota : Phase → ℕ}
    (hq : ∀ phase, 0 < quota phase) {xs : List ℝ} {s : State}
    (h : Run ρ quota lower xs s) : s.active.length ≤ quota s.schedule.phase := by
  induction h with
  | empty => exact Nat.zero_le _
  | pack _ _ _ _ hr _ => exact hr
  | advance _ next _ _ _ _ _ _ => exact hq next.phase

theorem Run.outside_nonempty {ρ lower : ℝ} {quota : Phase → ℕ}
    {xs : List ℝ} {s : State} (h : Run ρ quota lower xs s)
    (hphase : s.schedule.phase = .outside) : s.active ≠ [] := by
  cases h with
  | empty => cases hphase
  | pack => simp
  | advance => simp

theorem Run.volume {ρ lower : ℝ} {quota : Phase → ℕ} {xs : List ℝ} {s : State}
    (h : Run ρ quota lower xs s) : s.closedVolume + s.active.sum = xs.sum := by
  induction h with
  | empty => simp
  | pack _ x _ _ _ ih =>
    change _ + (x :: _).sum = (x :: _).sum
    simp only [List.sum_cons]
    linarith
  | advance _ _ _ _ x _ _ ih =>
    change (_ + _) + [x].sum = (x :: _).sum
    simp only [List.sum_cons, List.sum_nil, add_zero]
    linarith

theorem Run.closed_bound {ρ lower : ℝ} {quota : Phase → ℕ}
    {xs : List ℝ} {s : State} (h : Run ρ quota lower xs s) :
    ((quota .special : ℝ) * lower) * (s.schedule.special : ℝ) +
      ((quota .outside : ℝ) * lower) * (s.schedule.outside : ℝ) ≤ s.closedVolume := by
  induction h with
  | empty => simp
  | pack _ _ _ _ _ ih => exact ih
  | @advance xs s previous next order full x hx hx₀ ih =>
    have hs := list_length_mul_le_sum s.active lower
      (fun y hy => (previous.active_items y hy).1)
    rw [full] at hs
    rcases s with ⟨schedule, active, closed⟩
    cases order <;>
      simp only [Nat.cast_add, Nat.cast_one] at * <;>
      nlinarith

/-- No item is lost when the full active bin is removed. -/
theorem Run.item_count {ρ lower : ℝ} {quota : Phase → ℕ}
    {xs : List ℝ} {s : State} (h : Run ρ quota lower xs s) :
    xs.length = quota .special * s.schedule.special +
      quota .outside * s.schedule.outside + s.active.length := by
  induction h with
  | empty => simp
  | pack _ _ _ _ _ ih =>
    simp only [List.length_cons]
    omega
  | @advance xs s previous next order full x hx hx₀ ih =>
    rcases s with ⟨schedule, active, closed⟩
    cases order <;>
      simp only [List.length_cons, List.length_nil, Nat.mul_add, Nat.mul_one] at * <;> omega

/-- Every prefix of the actual item sequence pays for all removed bins.
Only quota arithmetic is assumed; the counter discrepancy and completed
bin volume bounds are consequences of the run. -/
theorem Run.prefix_volume {ρ lower target : ℝ} {quota : Phase → ℕ}
    (hρ : 1 ≤ ρ) (ha : (quota .special : ℝ) * lower ≤ target)
    (hgroup : (ρ + 1) * target ≤
      ρ * ((quota .special : ℝ) * lower) + (quota .outside : ℝ) * lower)
    (hfirst : target - (quota .special : ℝ) * lower ≤ lower)
    {xs : List ℝ} {s : State} (h : Run ρ quota lower xs s) :
    target * ((s.schedule.special : ℝ) + (s.schedule.outside : ℝ)) ≤ xs.sum := by
  have hn : 0 ≤ s.active.sum := List.sum_nonneg (fun x hx => (h.active_items x hx).2)
  have hc : s.schedule.phase = .outside →
      target - (quota .special : ℝ) * lower ≤ s.active.sum := by
    intro hp
    obtain ⟨x, hx⟩ : ∃ x, x ∈ s.active := by
      cases he : s.active with
      | nil => exact False.elim (h.outside_nonempty hp he)
      | cons x ys => exact ⟨x, by simp⟩
    have hs := List.single_le_sum (fun y hy => (h.active_items y hy).2) x hx
    linarith [(h.active_items x hx).1]
  apply h.schedule.prefix_volume hρ target ((quota .special : ℝ) * lower)
    ((quota .outside : ℝ) * lower) s.active.sum xs.sum ha hgroup hn hc
  rw [← h.volume]
  exact add_le_add h.closed_bound (le_refl _)

end QuotaGroups

end BinStretching
