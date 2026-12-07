module

public import BinStretching.StartingFrozenContinuation

/-! # A fixed causal small-item continuation preserving frozen bins

The chosen bin depends only on the present assigned loads. The total fold
has an exact prefix restart equation; feasibility is used only to certify
its physical insertion steps.
-/

@[expose] public section

namespace BinStretching.Starting.SmallOnline

open scoped BigOperators

structure State (m : ℕ) where
  physical : Fin m → List ℝ
  assigned : Fin m → ℝ

noncomputable def chooseBin {m : ℕ} (positive : 0 < m) (assigned : Fin m → ℝ) : Fin m := by
  classical
  exact if available : ∃ b, assigned b ≤ 12 then Classical.choose available else ⟨0, positive⟩

theorem chooseBin_load {m : ℕ} (positive : 0 < m) (assigned : Fin m → ℝ)
    (volume : (∑ b, assigned b) ≤ 12 * (m : ℝ)) : assigned (chooseBin positive assigned) ≤ 12 := by
  have available := exists_assigned_bin_le_twelve positive assigned volume
  simp only [chooseBin, dite_eq_left available]
  exact Classical.choose_spec available

noncomputable def advance {m : ℕ} (positive : 0 < m) (s : State m) (x : ℝ) : State m :=
  let b := chooseBin positive s.assigned
  ⟨Function.update s.physical b (x :: s.physical b), Function.update s.assigned b (s.assigned b + x)⟩

noncomputable def run {m : ℕ} (positive : 0 < m) (s : State m) (input : List ℝ) : State m :=
  input.foldl (advance positive) s

theorem run_spec {m : ℕ} {ε : ℝ} (positive : 0 < m) (s : State m)
    (frozen : Fin m → Prop) (input : List ℝ)
    (frozenHigh : ∀ b, frozen b → 12 < s.assigned b)
    (physicalUpper : ∀ b, ¬frozen b → (s.physical b).sum ≤ s.assigned b)
    (sizes : ∀ x ∈ input, 0 ≤ x ∧ x ≤ 6 - 2 * ε)
    (volume : (∑ b, s.assigned b) + input.sum ≤ 12 * (m : ℝ)) :
    PackingRun (fun _ => 18 - 2 * ε) s.physical input (run positive s input).physical ∧
      (∀ b, frozen b → (run positive s input).physical b = s.physical b) := by
  classical
  induction input generalizing s with
  | nil => exact ⟨.nil _, fun _ _ => rfl⟩
  | cons x tail ih =>
    have size := sizes x (by simp)
    have tailSizes : ∀ y ∈ tail, 0 ≤ y ∧ y ≤ 6 - 2 * ε :=
      fun y member => sizes y (List.mem_cons_of_mem _ member)
    have tailNonneg := List.sum_nonneg (fun y member => (tailSizes y member).1)
    have before : (∑ b, s.assigned b) ≤ 12 * (m : ℝ) := by
      simp only [List.sum_cons] at volume
      linarith [size.1]
    let b := chooseBin positive s.assigned
    have low : s.assigned b ≤ 12 := chooseBin_load positive s.assigned before
    have active : ¬frozen b := fun fixed => not_lt_of_ge low (frozenHigh b fixed)
    let next := advance positive s x
    have nextFrozen : ∀ i, frozen i → 12 < next.assigned i := by
      intro i fixed
      have different : i ≠ b := fun same => active (same ▸ fixed)
      simpa only [next, advance, b, Function.update_of_ne different] using frozenHigh i fixed
    have nextUpper : ∀ i, ¬frozen i → (next.physical i).sum ≤ next.assigned i := by
      intro i live
      by_cases same : i = b
      · subst i
        simp only [next, advance, b, Function.update_self, List.sum_cons]
        linarith [physicalUpper b active]
      · simpa only [next, advance, b, Function.update_of_ne same] using physicalUpper i live
    have nextVolume : (∑ i, next.assigned i) + tail.sum ≤ 12 * (m : ℝ) := by
      dsimp only [next, advance]
      rw [sum_update_value]
      simp only [List.sum_cons] at volume
      linarith
    obtain ⟨later, fixed⟩ := ih next nextFrozen nextUpper tailSizes nextVolume
    refine ⟨.cons b x size.1 (by linarith [physicalUpper b active, size.2]) later, ?_⟩
    intro i old
    have different : i ≠ b := fun same => active (same ▸ old)
    simpa only [run, List.foldl_cons, next, advance, b, Function.update_of_ne different] using fixed i old

end BinStretching.Starting.SmallOnline
