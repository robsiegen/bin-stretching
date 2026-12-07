module

public import BinStretching.FillUpProfiles
public import BinStretching.RuleOneRouting

/-! # Initial proof records without preselected future bins -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

noncomputable def initialFF (m : ℕ) {ε : ℝ} (hε : Admissible ε) (kind : FFKind) : FFMethod ε kind := by
  let capacity : Fin m → ℝ := fun _ => if kind = .large then 9 - ε else 18 - 2 * ε
  let upper : Fin m → ℝ := fun _ => match kind with
    | .firstSmall => (10 + 6 * ε) / 3
    | .secondSmall => 5 + 3 * ε
    | .easy => 6 + 2 * ε
    | .quarter | .quarterMinus => (9 - ε) / 2
    | .large => 9 - ε
  refine FFMethod.initial kind m capacity upper (fun _ => 0) ?_ (fun _ => le_rfl) ?_
  · intro i
    dsimp [capacity]
    split_ifs <;> linarith [hε.2]
  · cases kind <;> simp only [FFConditions, capacity, upper, reduceCtorEq, ↓reduceIte]
    · exact ⟨trivial, fun _ => by linarith [hε.2], fun _ _ _ => le_rfl, fun _ => by linarith [hε.2]⟩
    · exact ⟨trivial, fun _ => by linarith [hε.2], by simp [OrderedFirstFit.initial]⟩
    · exact ⟨trivial, fun _ => by linarith [hε.2], by simp [OrderedFirstFit.initial]⟩
    · exact ⟨trivial, fun _ => by linarith [hε.2], fun _ _ _ => le_rfl, fun _ => by linarith [hε.2]⟩
    · exact ⟨trivial, by simp [OrderedFirstFit.initial]⟩
    · exact ⟨fun _ => by linarith [hε.2], fun _ => le_rfl,
        fun _ _ => by linarith [hε.2], fun _ _ => by linarith [hε.2], by simp [OrderedFirstFit.initial]⟩

noncomputable def initialHard {ε : ℝ} (hε : Admissible ε) (β₀ : ℝ)
    (upper : β₀ ≤ 6 - 6 * ε) (kind : HardKind) : HardMethod ε kind := by
  cases kind
  · exact HardMethod.initial .quarterPlus (betaThree ε β₀)
      (betaThree_bounds hε upper).1 (betaThree_bounds hε upper).2
  · exact HardMethod.initial .largeMinus (betaTwo ε β₀)
      (beta_bounds hε upper .two).1 (beta_bounds hε upper .two).2
  · exact HardMethod.initial .largePlusBefore (betaTwo ε β₀)
      (beta_bounds hε upper .two).1 (beta_bounds hε upper .two).2
  · exact HardMethod.initial .largePlusAfter (betaThree ε β₀)
      (beta_bounds hε upper .three).1 (beta_bounds hε upper .three).2

noncomputable def initialMethods (m : ℕ) {ε : ℝ} (hε : Admissible ε)
    (β₀ : ℝ) (upper : β₀ ≤ 6 - 6 * ε) : Methods ε where
  ff := initialFF m hε
  hard := initialHard hε β₀ upper
  immediate := []
  immediate_size := by simp

theorem initialFF_empty (m : ℕ) {ε : ℝ} (hε : Admissible ε) (kind : FFKind) :
    (initialFF m hε kind).state = OrderedFirstFit.initial m := by cases kind <;> rfl

theorem initial_exists {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε β₀ : ℝ)
    (unused special sources : Finset (Fin m)) (hε : Admissible ε) (upper : β₀ ≤ 6 - 6 * ε) :
    ∃ s : State m ε ignored,
      PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources [] s ∧
      s.base = FillUpExecution.initial unused special ignored initialΦ ∧
      s.funding = StageOneFunding.initial sources ∧ s.layout.methods = initialMethods m hε β₀ upper := by
  apply PhysicalMethodRun.initial_exists
  · intro kind
    change (initialFF m hε kind).state.opened = 0
    rw [initialFF_empty]
    rfl
  · intro kind; cases kind <;> rfl
  · intro kind; cases kind <;> rfl
  · rfl

end BinStretching.FillUpPolicy
