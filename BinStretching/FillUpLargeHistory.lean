module

public import BinStretching.FillUpLargeTypes

/-! # Strict large-item sizes are preserved by concrete action traces -/

@[expose] public section

namespace BinStretching.RuleOne

open Controller FillUpPolicy
attribute [local instance] Classical.propDecidable

def StrictLarge {ε : ℝ} (a : Methods ε) : Prop :=
  (∀ i x, x ∈ (a.ff .large).state.own i → 6 + 2 * ε < x) ∧
  (∀ k, k ≠ .quarterPlus → ∀ x, x ∈ (a.hard k).items → 6 + 2 * ε < x)

theorem own_strict_insert {n : ℕ} (own : Fin n → List ℝ) (j : Fin n) (x lower : ℝ)
    (before : ∀ i y, y ∈ own i → lower < y) (size : lower < x) :
    ∀ i y, y ∈ Function.update own j (x :: own j) i → lower < y := by
  intro i y member
  by_cases same : i = j
  · subst i
    rw [Function.update_self] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact size
    · exact before j y member
  · rw [Function.update_of_ne same] at member
    exact before i y member

theorem StrictLarge.withFF {ε : ℝ} {a : Methods ε} (before : StrictLarge a)
    (k : FFKind) (next : FFMethod ε k)
    (safe : k = .large → ∀ i x, x ∈ next.state.own i → 6 + 2 * ε < x) :
    StrictLarge (a.withFF k next) := by
  constructor
  · by_cases same : k = .large
    · subst k
      exact safe rfl
    · change ∀ i x, x ∈ (Function.update a.ff k next .large).state.own i → _
      rw [Function.update_of_ne (Ne.symm same)]
      exact before.1
  · exact before.2

theorem StrictLarge.withHard {ε : ℝ} {a : Methods ε} (before : StrictLarge a)
    (k : HardKind) (next : HardMethod ε k)
    (safe : k ≠ .quarterPlus → ∀ x, x ∈ next.items → 6 + 2 * ε < x) :
    StrictLarge (a.withHard k next) := by
  refine ⟨before.1, ?_⟩
  intro other large x member
  change x ∈ (Function.update a.hard k next other).items at member
  by_cases same : other = k
  · subst other
    rw [Function.update_self] at member
    exact safe large x member
  · rw [Function.update_of_ne same] at member
    exact before.2 other large x member

namespace Controller

theorem Operation.preserves_strict_large {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (op : Operation initial capacity ignored ε s items t) (before : StrictLarge s.layout.methods)
    (gate : ∀ action ∈ op.events, action.chargesLarge → ∀ x ∈ items, 6 + 2 * ε < x) :
    StrictLarge t.layout.methods := by
  cases op with
  | replan kind plan =>
    apply before.withFF kind plan.method
    intro same
    subst kind
    exact before.1
  | @ffPack kind a =>
    apply before.withFF kind _
    intro same
    subst kind
    apply own_strict_insert _ _ _ _ before.1
    exact gate _ (List.mem_singleton_self _) (by simp [Action.chargesLarge]) _ (by simp)
  | @ffOpen kind a choice pool batch =>
    apply before.withFF kind _
    intro same
    subst kind
    apply own_strict_insert _ _ _ _ before.1
    exact gate _ (List.mem_singleton_self _) (by simp [FFKind.openAction, Action.chargesLarge]) _ (by simp)
  | @mixed kind a =>
    apply before.withFF kind _
    intro same
    subst kind
    exact before.1
  | retained => exact before
  | @hardPack kind a =>
    apply before.withHard kind _
    intro large x member
    change x ∈ a.x :: (s.layout.methods.hard kind).items at member
    rcases List.mem_cons.mp member with rfl | member
    · exact gate _ (List.mem_singleton_self _) (by simpa [Action.chargesLarge] using large) _ (by simp)
    · exact before.2 kind large x member
  | @hardStart kind a =>
    apply before.withHard kind _
    intro large x member
    change x ∈ a.x :: (s.layout.methods.hard kind).items at member
    rcases List.mem_cons.mp member with rfl | member
    · exact gate _ (List.mem_singleton_self _) (by simpa [Action.chargesLarge] using large) _ (by simp)
    · exact before.2 kind large x member
  | @hardAdvance kind a pool batch =>
    apply before.withHard kind _
    intro large x member
    change x ∈ a.x :: (s.layout.methods.hard kind).items at member
    rcases List.mem_cons.mp member with rfl | member
    · exact gate _ (List.mem_singleton_self _) (by simpa [Action.chargesLarge] using large) _ (by simp)
    · exact before.2 kind large x member
  | immediate => exact before
  | promote => exact before
  | stageTwo => exact before
  | stageThree => exact before
  | stageFour => exact before
  | finishFunding => exact before

theorem ActionTrace.preserves_strict_large {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {first last : List (Fin m)} {items : List ℝ} {events : List (Action m)}
    (trace : ActionTrace initial capacity ignored ε s first items events t last)
    (before : StrictLarge s.layout.methods)
    (gate : ∀ action ∈ events, action.chargesLarge → ∀ x ∈ items, 6 + 2 * ε < x) :
    StrictLarge t.layout.methods := by
  induction trace with
  | refl => exact before
  | next previous op physical ih =>
    apply op.preserves_strict_large
    · apply ih
      intro action member large x hx
      exact gate action (List.mem_append_left _ member) large x (List.mem_append_right _ hx)
    · intro action member large x hx
      exact gate action (List.mem_append_right _ member) large x (List.mem_append_left _ hx)

end Controller
end BinStretching.RuleOne
