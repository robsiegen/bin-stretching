module

public import BinStretching.FillUpProgress

/-! # Executing a stage request without consuming its triggering item -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

def StageEvents {m : ℕ} (action : Action m) (events : List (Action m)) : Prop :=
  events = [action] ∨ (action = .stageTwo ∧ events = [.finishFunding, .stageTwo])

theorem Prepared.requested_stage {m : ℕ} {ε initialΦ β₀ x : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    (r : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs) (hε : Admissible ε)
    (action : Action m) (notPacking : action.packedBin = none) (progress : Progress r x action) :
    ∃ (r' : Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs) (events : List (Action m)),
      StageEvents action events ∧
      r'.state.base.physical.packing = r.state.base.physical.packing ∧
      stageRank r.state.base.table.stage < stageRank r'.state.base.table.stage ∧
      ActionTrace initial capacity ignored ε r.state r.firstUse [] events r'.state r'.firstUse := by
  cases action <;> simp only [Action.packedBin, reduceCtorEq] at notPacking
  all_goals try contradiction
  case stageTwo =>
    have stage := progress.1
    have short := progress.2
    cases done : r.state.funding.finished with
    | false =>
      obtain ⟨next, nextStage, packing, _, _, _, trace⟩ := r.finish_stage_one hε stage done short
      refine ⟨next, [.finishFunding, .stageTwo], Or.inr ⟨rfl, rfl⟩, packing, ?_, trace⟩
      rw [stage, nextStage]; decide
    | true =>
      have inv := (r.run.invariants hε).1.invariants.1.components.1
      obtain ⟨pool, _, _, _, batch, _⟩ := inv.tracked.stage_two_exists inv.physical inv.table stage
      let op := Operation.stageTwo (initial := initial) (capacity := capacity) r.state stage pool batch
      let next := r.advance hε op trivial trivial trivial trivial
      refine ⟨next, [.stageTwo], Or.inl rfl, rfl, ?_, op.trace trivial r.firstUse⟩
      change stageRank r.state.base.table.stage < stageRank .two
      rw [stage]; decide
  case stageThree =>
    obtain ⟨next, nextStage, packing, _, _, _, _, trace⟩ := r.stage_three hε progress
    refine ⟨next, [.stageThree], Or.inl rfl, packing, ?_, trace⟩
    rw [show r.state.base.table.stage = .two from progress, nextStage]; decide
  case stageFour =>
    obtain ⟨next, nextStage, physical, _, _, trace⟩ := r.stage_four hε progress
    refine ⟨next, [.stageFour], Or.inl rfl, congrArg PhysicalPool.State.packing physical, ?_, trace⟩
    rw [show r.state.base.table.stage = .three from progress, nextStage]; decide

end BinStretching.FillUpPolicy
