module

public import BinStretching.FillUpBoundedOwnership

/-! # At exhaustion, only grouped methods cover initially empty bins -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
open scoped BigOperators

theorem Result.initial_bounded_ownership {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder) (barrier : Fin m) :
    BoundedOwnership barrier result.before.state := by
  intro kind bounded b member
  rcases kind with kind | (kind | kind)
  · have opened : (result.before.state.layout.methods.ff kind).state.opened = 0 := by
      rw [result.initialMethods]
      change (initialFF m result.assumptions.admissible kind).state.opened = 0
      rw [initialFF_empty]
      rfl
    have empty : result.before.state.layout.owned (.inl kind) = ∅ := by
      apply Finset.card_eq_zero.mp
      simp [Layout.owned, FFBinding.owned, opened]
    rw [empty] at member
    exact False.elim (Finset.notMem_empty _ member)
  · exact False.elim bounded
  · have empty : result.before.state.layout.methods.immediate = [] := by rw [result.initialMethods]; rfl
    have none : result.before.state.layout.owned (.inr (.inr kind)) = ∅ := by
      apply Finset.card_eq_zero.mp
      simp [Layout.owned, empty]
    rw [none] at member
    exact False.elim (Finset.notMem_empty _ member)

theorem Result.bounded_ownership {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty) :
    BoundedOwnership barrier result.final.prepared.state :=
  result.execution.preserves_bounded_ownership barrier witness notPair nonempty
    (result.initialUpdate.preserves_bounded_ownership (result.initial_bounded_ownership barrier))

theorem Result.bounded_family_empty_coverage {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty)
    (kind : Family) (bounded : BoundedFamily kind) :
    classes.empty ∩ result.final.prepared.state.layout.owned kind = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b member
  obtain ⟨empty, owned⟩ := Finset.mem_inter.mp member
  have order := result.bounded_ownership barrier witness notPair nonempty kind bounded b owned
  have run := (result.final.prepared.run.invariants result.assumptions.admissible).1.invariants.1
  have barrierUnused := run.from_initial.pool_steps.unused_subset
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp witness).1).1
  exact nonempty (result.assumptions.geometry.emptySuffix b (result.assumptions.emptyInitial empty)
    empty barrier barrierUnused order)

theorem Result.grouped_empty_coverage {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (exhausted : Exhausted classes result.final.prepared.state)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (notPair : barrier ∉ classes.pairs) (nonempty : barrier ∉ classes.empty) :
    classes.empty.card ≤
      (classes.empty ∩ result.final.prepared.state.layout.owned (.inl .quarterMinus)).card +
      ∑ kind : HardKind, (classes.empty ∩ result.final.prepared.state.layout.owned (.inr (.inl kind))).card := by
  have coverage := result.exhausted_coverage exhausted
  have ff (kind : FFKind) :
      (classes.empty ∩ result.final.prepared.state.layout.owned (.inl kind)).card =
      if kind = .quarterMinus then
        (classes.empty ∩ result.final.prepared.state.layout.owned (.inl .quarterMinus)).card else 0 := by
    by_cases same : kind = .quarterMinus
    · subst kind; simp
    · rw [result.bounded_family_empty_coverage barrier witness notPair nonempty (.inl kind) same]
      simp [same]
  have immediate (kind : Unit) :
      (classes.empty ∩ result.final.prepared.state.layout.owned (.inr (.inr kind))).card = 0 := by
    rw [result.bounded_family_empty_coverage barrier witness notPair nonempty (.inr (.inr kind)) trivial]
    rfl
  have ffEq := funext ff
  simp only [Fintype.sum_sum_type] at coverage
  rw [ffEq] at coverage
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    immediate, Finset.sum_const_zero, add_zero] using coverage

end BinStretching.FillUpPolicy
