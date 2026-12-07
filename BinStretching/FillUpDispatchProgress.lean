module

public import BinStretching.FillUpHardProgress
public import BinStretching.FillUpFFProgress

/-! # Every dispatcher branch progresses while an initial empty bin remains -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

section

variable {m : ℕ} {ε initialΦ : ℝ} {initial ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ}
  (classes : Classes m)
  (r : Prepared initial (fun _ => 18 - 2 * ε) ignored initialΦ ε classes.betaInitial unused special sources xs)
  (geometry : Geometry ε initial ignored unused classes) (hε : Admissible ε)
  (initialSubset : special ⊆ unused) (initialOrder : BinPool.Ordered (BinPool.initial unused special))
  (specialReserve : (FillUpPolicy.special r.state.base.physical.pool).Nonempty)
  (emptyReserve : (classes.emptyOutside r.state.base.physical.pool).Nonempty)

include geometry hε initialSubset initialOrder specialReserve emptyReserve

theorem Prepared.own_progress
    (funding : r.state.base.table.stage = .one → r.state.funding.available.Nonempty)
    (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ r.state.base.physical.packing.Φ) (sizeBound : x ≤ 12) :
    Progress r x (ownDispatch initial (fun _ => 18 - 2 * ε) classes r.state
      (classify ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x) x) := by
  have inv := (r.run.invariants hε).1.invariants.1
  have poolInv := inv.components.1.physical.components.2.1.invariants initialSubset initialOrder
  have range := classify_range ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x nonneg sizeBound
  unfold ownDispatch
  cases ff : (classify ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x).ff with
  | some kind =>
    dsimp only
    cases search : ffSearch initial (fun _ => 18 - 2 * ε) r.state kind x with
    | none =>
      exact r.ff_progress classes geometry hε initialSubset initialOrder specialReserve emptyReserve funding
        kind x nonneg within sizeBound ff search
    | some j => exact r.ff_pack_classified classes hε kind x nonneg within sizeBound ff j search
  | none =>
    dsimp only
    cases hard : (classify ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x).hard r.state.base.table.stage with
    | some kind => exact r.hard_progress classes geometry hε poolInv.1 specialReserve emptyReserve kind x nonneg within sizeBound hard
    | none =>
      dsimp only
      generalize he : classify ε (beta ε classes.betaInitial r.state.base.table.stage) r.state.base.table.stage x = item at ff hard range ⊢
      cases item <;> simp only [ItemKind.ff, ItemKind.hard] at ff hard
      all_goals try contradiction
      case large =>
        change Progress r x (if r.state.funding.available.card < 3 then .stageTwo else chooseSpecial r.state.base.physical.pool Action.large)
        split_ifs with short
        · exact ⟨range.2.2, short⟩
        · apply chooseSpecial_property _ _ (Progress r x) specialReserve
          intro b chosen
          have member := ((first_spec _ _).mp (chooseSpecial_spec _ _ (by intro a b h; cases h; rfl)
            (by intro b h; cases h) b chosen)).1
          obtain ⟨inside, untouched⟩ := Finset.mem_sdiff.mp member
          exact r.large_open classes geometry hε x nonneg within range b (poolInv.1 inside) untouched inside (Nat.le_of_not_gt short)
      case big =>
        apply chooseSpecial_property _ _ (Progress r x) specialReserve
        intro b chosen
        have member := ((first_spec _ _).mp (chooseSpecial_spec _ _ (by intro a b h; cases h; rfl)
          (by intro b h; cases h) b chosen)).1
        obtain ⟨inside, untouched⟩ := Finset.mem_sdiff.mp member
        have unusedNow := poolInv.1 inside
        have level := geometry.initialBound b (inv.from_initial.pool_steps.unused_subset unusedNow)
        exact r.immediate_open classes hε x nonneg within b unusedNow untouched range.1.le
          (fresh_special_fits level range.2) (fun outside => False.elim (outside inside))
      case top =>
        obtain ⟨b, chosen⟩ := classes.chooseEasy_exists r.state.base.physical.pool emptyReserve
        change Progress r x (match classes.chooseEasy r.state.base.physical.pool with
          | some b => .immediate b | none => .missingEligible)
        rw [chosen]
        obtain ⟨unusedNow, untouched, notPair⟩ := classes.chooseEasy_member r.state.base.physical.pool poolInv.1 geometry.emptyNotPair b chosen
        have level := geometry.otherBound b (inv.from_initial.pool_steps.unused_subset unusedNow) notPair
        exact r.immediate_open classes hε x nonneg within b unusedNow untouched (by linarith [range.1, hε.1])
          (fresh_easy_fits hε level range.2) (fun _ => range.1.le)

theorem Prepared.dispatch_progress
    (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ r.state.base.physical.packing.Φ) (sizeBound : x ≤ 12) :
    Progress r x (dispatch initial (fun _ => 18 - 2 * ε) classes r.state r.firstUse x) := by
  classical
  unfold dispatch
  split_ifs with finished
  · exact ⟨finished.1, by rw [finished.2]; simp⟩
  · have funding : r.state.base.table.stage = .one → r.state.funding.available.Nonempty := by
      intro stage
      exact Finset.nonempty_iff_ne_empty.mpr (fun empty => finished ⟨stage, empty⟩)
    have own := r.own_progress classes geometry hε initialSubset initialOrder specialReserve emptyReserve funding x nonneg within sizeBound
    dsimp only
    split_ifs
    · cases search : removedSearch initial (fun _ => 18 - 2 * ε) r.state.base.physical r.firstUse x with
      | none => exact own
      | some b =>
        obtain ⟨next, packed, _, _, trace⟩ := r.removed_from_search hε r.firstUse x nonneg within b search
        exact ⟨next, packed, trace⟩
    · exact own

end
end BinStretching.FillUpPolicy
