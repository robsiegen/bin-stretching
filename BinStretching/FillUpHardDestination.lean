module

public import BinStretching.FillUpDestination
public import BinStretching.FillUpHardSizes

/-! # Physical destinations of quota groups -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

structure HardDestination {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (kind : HardKind) (phase : GroupSchedule.Phase) (b : Fin m) : Prop where
  unused : b ∈ s.base.physical.pool.unused
  untouched : b ∉ s.base.physical.pool.touched
  choice : b ∈ s.base.physical.pool.special ↔ phase = .special
  location : HardLocation initial ε classes.betaInitial s.base.table.stage kind phase b

theorem chooseHard_destination {m : ℕ} {ε : ℝ} {initial ignored : Fin m → ℝ}
    {unused : Finset (Fin m)} (classes : Classes m) (s : State m ε ignored)
    (geometry : Geometry ε initial ignored unused classes) (hε : Admissible ε)
    (specialSubset : s.base.physical.pool.special ⊆ s.base.physical.pool.unused)
    (kind : HardKind) (phase : GroupSchedule.Phase) (accept : Fin m → Action m)
    (injective : Function.Injective accept)
    (badSpecial : ∀ b, Action.missingSpecial ≠ accept b)
    (badStage : ∀ b, nextStage s.base.table.stage ≠ accept b)
    (badExhausted : ∀ b, Action.exhausted ≠ accept b)
    (b : Fin m) (chosen : chooseHard classes s kind phase accept = accept b) :
    HardDestination initial classes s kind phase b := by
  classical
  unfold chooseHard at chosen
  split_ifs at chosen with specialPhase
  · have found := chooseSpecial_spec _ accept injective badSpecial b chosen
    have member := ((first_spec _ _).mp found).1
    obtain ⟨inside, untouched⟩ := Finset.mem_sdiff.mp member
    refine ⟨specialSubset inside, untouched, ⟨fun _ => specialPhase, fun _ => inside⟩, ?_⟩
    intro outsidePhase
    rw [specialPhase] at outsidePhase
    cases outsidePhase
  · cases phase with
    | special => exact False.elim (specialPhase rfl)
    | outside =>
      by_cases minus : kind = .largeMinus
      · subst kind
        simp only [beq_self_eq_true] at chosen
        have destination := classes.outside_choice geometry hε s.base.table.stage s.base.physical.pool
          accept injective badStage badExhausted b chosen
        exact ⟨destination.1, destination.2.1, by simp [destination.2.2.1], fun _ => destination.2.2.2⟩
      · have falseTest : (kind == .largeMinus) = false := by simp [minus]
        rw [falseTest] at chosen
        have destination := chooseOutside_spec classes ε s.base.table.stage s.base.physical.pool false
          accept injective badStage badExhausted b chosen
        rcases destination with impossible | found
        · cases impossible.1
        · have member := ((first_spec _ _).mp found.2).1
          obtain ⟨outside, empty⟩ := Finset.mem_inter.mp member
          obtain ⟨fresh, notSpecial⟩ := Finset.mem_sdiff.mp outside
          obtain ⟨hu, ht⟩ := Finset.mem_sdiff.mp fresh
          refine ⟨hu, ht, by simp [notSpecial], ?_⟩
          intro _
          simp only [minus, ↓reduceIte]
          exact geometry.emptyZero b empty

end BinStretching.FillUpPolicy
