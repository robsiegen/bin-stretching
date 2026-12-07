module

public import BinStretching.StartingFallbackRouting

/-! # Physical accounting survives arbitrary prescribed and fallback steps -/

@[expose] public section

namespace BinStretching.Starting.Fallback

open scoped BigOperators

structure Ledger {m : ℕ} (ε : ℝ) (past : List ℝ) (s : State m) : Prop where
  occupied : Occupied s
  physical : PhysicalInvariant ε past s.raw
  account : AccountInvariant s.raw
  items : ItemInvariant past s.raw
  upper : VirtualUpper s.raw
  frozen : FrozenInvariant ε s.raw

theorem Ledger.ofResult {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (none : ¬∃ b, result.final.tag b = .empty) : Ledger ε result.consumed (ofStarting result.final) := by
  have ready := result.history.state.ready
  refine ⟨ofStarting_occupied none, ?_, ready.account, ?_, ready.upper, result.frozen_volume⟩
  · simpa only [PhysicalInvariant, ofStarting, List.sum_reverse] using ready.physical
  · exact ⟨ready.items.1.trans (List.reverse_perm _), ready.items.2.trans (List.reverse_perm _)⟩

theorem advance_account {m : ℕ} {ε x : ℝ} {s t : State m}
    (occupied : Occupied s) (before : AccountInvariant s.raw) (nonneg : 0 ≤ x)
    (step : advance ε s x = some t) : AccountInvariant t.raw := by
  obtain ⟨b, active, _, physical, _, assigned, frozen⟩ := advance_data occupied step
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rw [assigned]
    by_cases same : a = b
    · subst a; simpa only [Function.update_self] using add_nonneg (before.1 b) nonneg
    · simpa only [Function.update_of_ne same] using before.1 a
  · rw [assigned, physical, sum_update_value, sum_update_list, before.2.1]
    ring
  · intro a live
    rw [assigned, physical]
    by_cases same : a = b
    · subst a
      simp only [Function.update_self, List.sum_cons]
      linarith [before.2.2 b active]
    · simp only [Function.update_of_ne same]
      exact before.2.2 a (fun old => live ((frozen a).mpr old))

theorem advance_upper {m : ℕ} {ε x : ℝ} {s t : State m}
    (occupied : Occupied s) (before : VirtualUpper s.raw) (step : advance ε s x = some t) : VirtualUpper t.raw := by
  obtain ⟨b, active, _, _, virtual, assigned, frozen⟩ := advance_data occupied step
  intro a live
  rw [virtual, assigned]
  by_cases same : a = b
  · subst a
    simp only [Function.update_self, List.sum_cons]
    linarith [before b active]
  · simp only [Function.update_of_ne same]
    exact before a (fun old => live ((frozen a).mpr old))

theorem advance_frozen_preserved {m : ℕ} {ε x : ℝ} {s t : State m}
    (occupied : Occupied s) (step : advance ε s x = some t) : FrozenPreserved s.raw t.raw := by
  obtain ⟨b, active, _, physical, virtual, assigned, frozen⟩ := advance_data occupied step
  intro a old
  have different : a ≠ b := fun same => active (same ▸ old)
  refine ⟨(frozen a).mpr old, ?_, ?_, ?_⟩
  · rw [physical, Function.update_of_ne different]
  · rw [virtual, Function.update_of_ne different]
  · rw [assigned, Function.update_of_ne different]

theorem Ledger.advance {m : ℕ} {ε x : ℝ} {past : List ℝ} {s t : State m}
    (before : Ledger ε past s) (nonneg : 0 ≤ x) (step : advance ε s x = some t) : Ledger ε (past ++ [x]) t := by
  obtain ⟨b, active, fits, physical, virtual, _, frozen⟩ := advance_data before.occupied step
  have placed := put_physical before.physical before.account b x .empty active nonneg fits
  have placedItems := put_items before.items b x .empty
  have reordered : (x :: past).Perm (past ++ [x]) := by
    simpa only [List.singleton_append] using (List.perm_append_comm : ([x] ++ past).Perm (past ++ [x]))
  refine ⟨advance_occupied before.occupied step, ?_, advance_account before.occupied before.account nonneg step,
    ?_, advance_upper before.occupied before.upper step, ?_⟩
  · unfold PhysicalInvariant at placed ⊢
    rw [physical]
    simpa only [put, List.sum_append, List.sum_cons, List.sum_nil, add_zero, add_comm x, zero_add] using placed
  · change (Starting.items t.raw.physical).Perm _ ∧ (Starting.items t.raw.virtual).Perm _
    rw [physical, virtual]
    exact ⟨placedItems.1.trans reordered, placedItems.2.trans reordered⟩
  · intro a fixed
    have old := (frozen a).mp fixed
    rw [(advance_frozen_preserved before.occupied step a old).2.2.2]
    exact before.frozen a old

theorem Ledger.assigned_sum {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m} (ledger : Ledger ε past s) :
    (∑ b, s.raw.assigned b) = past.sum := ledger.account.2.1.trans ledger.physical.2.2

theorem Ledger.virtual_weight {m : ℕ} {ε : ℝ} {past : List ℝ} {s : State m}
    (ledger : Ledger ε past s) (w : ℝ → ℕ) : (∑ b, ((s.raw.virtual b).map w).sum) = (past.map w).sum := by
  simpa only [items_weight_sum] using (ledger.items.2.map w).sum_eq

theorem advance_bin_weight {m : ℕ} {ε x : ℝ} {s t : State m}
    (occupied : Occupied s) (step : advance ε s x = some t) (w : ℝ → ℕ) (b : Fin m) :
    ((s.raw.virtual b).map w).sum ≤ ((t.raw.virtual b).map w).sum := by
  obtain ⟨selected, _, _, _, virtual, _, _⟩ := advance_data occupied step
  rw [virtual]
  by_cases same : b = selected
  · subst b; simp
  · simp only [Function.update_of_ne same, le_refl]

end BinStretching.Starting.Fallback
