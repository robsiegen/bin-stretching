module

public import BinStretching.FillUpProgress

/-! # Quota dispatch always packs or advances a stage before exhaustion -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem first_singleton {m : ℕ} (b : Fin m) : first {b} = some b := by
  apply (first_spec _ _).mpr
  refine ⟨by simp, ?_⟩
  intro a ha
  have same : a = b := Finset.mem_singleton.mp ha
  subst a
  exact le_rfl


theorem Prepared.hard_progress {m : ℕ} {ε initialΦ : ℝ} {initial ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    (classes : Classes m)
    (r : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources xs)
    (geometry : Geometry ε initial ignored unused classes) (hε : Admissible ε)
    (specialSubset : r.state.base.physical.pool.special ⊆ r.state.base.physical.pool.unused)
    (specialReserve : (FillUpPolicy.special r.state.base.physical.pool).Nonempty)
    (emptyReserve : (classes.emptyOutside r.state.base.physical.pool).Nonempty)
    (kind : HardKind) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ r.state.base.physical.packing.Φ)
    (sizeBound : x ≤ 12)
    (selected : (classify ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x).hard
      r.state.base.table.stage = some kind) : Progress r x (hardDispatch classes r.state kind) := by
  have props := ItemKind.hard_properties hε geometry.betaBound
    (classify_range _ _ _ x nonneg sizeBound) selected
  have notOne : r.state.base.table.stage ≠ .one := by
    intro same
    have enabled := props.2.2.1
    rw [same] at enabled
    cases kind <;> contradiction
  rcases r.hardReady.live_record kind props.2.1 with empty | ⟨b, binding, bounds, location⟩
  · have noActive : first (r.state.base.table.active kind.tableKind) = none := (first_none _).mpr empty.2
    change Progress r x (match first (r.state.base.table.active kind.tableKind) with
      | none => chooseSpecial r.state.base.physical.pool (.hardStart kind)
      | some b => _)
    rw [noActive]
    apply chooseSpecial_property _ _ (Progress r x) specialReserve
    intro b chosen
    have destination := chooseHard_destination classes r.state geometry hε specialSubset kind .special
      (Action.hardStart kind) (by intro a b h; cases h; rfl) (by intro b h; cases h)
      (by intro b h; cases hs : r.state.base.table.stage <;> simp [nextStage, hs] at h)
      (by intro b h; cases h) b (by simpa only [chooseHard, ↓reduceIte] using chosen)
    exact r.hard_start classes geometry hε kind x nonneg within sizeBound selected empty.1 empty.2 b destination
  · unfold hardDispatch
    rw [binding.active, first_singleton]
    split_ifs with room
    · exact r.hard_pack classes geometry hε kind x nonneg within sizeBound selected b binding bounds location room
    · have full : (r.state.layout.methods.hard kind).state.active.length =
          kind.quota (r.state.layout.methods.hard kind).state.schedule.phase :=
        le_antisymm ((r.state.layout.methods.hard kind).run.active_quota kind.quota_pos) (Nat.le_of_not_gt room)
      dsimp only
      apply chooseHard_property classes r.state kind _ _ (Progress r x) specialReserve emptyReserve
        (fun notFour => nextStage_progress r notOne notFour)
      intro next chosen
      have destination := chooseHard_destination classes r.state geometry hε specialSubset kind _
        (Action.hardAdvance kind _) (by intro a b h; cases h; rfl) (by intro b h; cases h)
        (by intro b h; cases hs : r.state.base.table.stage <;> simp [nextStage, hs] at h)
        (by intro b h; cases h) next chosen
      exact r.hard_advance classes geometry hε kind x nonneg within sizeBound selected b binding full next destination

end BinStretching.FillUpPolicy
