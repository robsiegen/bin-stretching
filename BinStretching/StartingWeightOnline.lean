module

public import BinStretching.StartingSmallOnlineInvariant
public import BinStretching.OnlineCausalContinuation

/-! # Weight saturation admits a uniform causal continuation -/

@[expose] public section

namespace BinStretching.Starting

open OnlinePacking
open scoped BigOperators

theorem small_canContinue {m : ℕ} {ε : ℝ} {past : List ℝ}
    (positive : 0 < m) (state : SmallOnline.State m) (frozen : Fin m → Prop)
    (frozenHigh : ∀ b, frozen b → 12 < state.assigned b)
    (physicalUpper : ∀ b, ¬frozen b → (state.physical b).sum ≤ state.assigned b)
    (volume : (∑ b, state.assigned b) = past.sum)
    (small : ∀ future, ListFeasible m (past ++ future) → ∀ x ∈ future, x ≤ 6 - 2 * ε) :
    CanContinue (18 - 2 * ε) past state.physical := by
  let valid := fun observed (s : SmallOnline.State m) =>
    (∀ b, frozen b → 12 < s.assigned b) ∧
    (∀ b, ¬frozen b → (s.physical b).sum ≤ s.assigned b) ∧
    (∑ b, s.assigned b) = (past ++ observed).sum
  let machine : CertifiedMachine m (18 - 2 * ε) past := {
    State := SmallOnline.State m
    physical := SmallOnline.State.physical
    initial := state
    valid := valid
    initial_valid := ⟨frozenHigh, physicalUpper, by simpa using volume⟩
    progress := by
      intro observed s x certified feasible
      have size : 0 ≤ x ∧ x ≤ 6 - 2 * ε :=
        ⟨(feasible.item_bounds x (by simp)).1, small (observed ++ [x]) feasible x (by simp)⟩
      have bound : (∑ b, s.assigned b) + x ≤ 12 * (m : ℝ) := by
        rw [certified.2.2]
        simpa only [List.sum_append, List.sum_singleton, add_assoc] using feasible.volume
      obtain ⟨nextFrozen, nextUpper, nextVolume, execution⟩ :=
        SmallOnline.advance_invariants positive s frozen certified.1 certified.2.1 size bound
      refine ⟨SmallOnline.advance positive s x, ⟨nextFrozen, nextUpper, ?_⟩, execution⟩
      rw [nextVolume, certified.2.2]
      simp only [List.sum_append, List.sum_singleton, add_assoc] }
  exact ⟨machine.continuation, rfl⟩

theorem weight_saturated_canContinue {m : ℕ} {ε : ℝ} {past : List ℝ}
    (hε : Admissible ε) (positive : 0 < m) (state : SmallOnline.State m) (frozen : Fin m → Prop)
    (frozenHigh : ∀ b, frozen b → 12 < state.assigned b)
    (physicalUpper : ∀ b, ¬frozen b → (state.physical b).sum ≤ state.assigned b)
    (volume : (∑ b, state.assigned b) = past.sum)
    (w : ℝ → ℕ) (paper : w = topWeight ε ∨ w = bigWeight ε ∨ w = largeWeight ε)
    (saturated : 4 * m ≤ (past.map w).sum) : CanContinue (18 - 2 * ε) past state.physical := by
  apply small_canContinue positive state frozen frozenHigh physicalUpper volume
  intro future feasible x member
  have bound := feasible.paper_weight_bound hε w paper
  rw [List.map_append, List.sum_append] at bound
  have zero : (future.map w).sum = 0 := by omega
  have weight := weight_sum_member w member
  rw [zero] at weight
  exact paper_weight_zero_small hε w paper (Nat.eq_zero_of_le_zero weight)

theorem Result.weight_canContinue {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (positive : 0 < m)
    (w : ℝ → ℕ) (paper : w = topWeight ε ∨ w = bigWeight ε ∨ w = largeWeight ε)
    (saturated : 4 * m ≤ (result.consumed.map w).sum) :
    CanContinue (18 - 2 * ε) result.consumed result.final.physical := by
  apply weight_saturated_canContinue hε positive ⟨result.final.physical, result.final.assigned⟩
    (fun b => result.final.tag b = .frozen)
    (fun b fixed => by have lower := result.frozen_volume b fixed; linarith [hε.1])
    result.history.state.ready.account.2.2
  · simpa only [List.sum_reverse] using
      result.history.state.ready.account.2.1.trans result.history.state.ready.physical.2.2
  · exact paper
  · exact saturated

end BinStretching.Starting
