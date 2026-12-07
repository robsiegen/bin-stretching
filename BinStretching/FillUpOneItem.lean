module

public import BinStretching.FillUpSuffixCausality

/-! # A reusable single-arrival fill-up transition

The choice below depends on the present certified runtime and current item,
not on a future input list. Its certified run can be reused with any suffix.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem AlgorithmRun.trans {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys zs input middle rest : List ℝ}
    {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    {u : Runtime initial credit initialΦ ε unused special classes zs}
    (first : AlgorithmRun initial credit initialΦ ε unused special classes r input t middle)
    (later : AlgorithmRun initial credit initialΦ ε unused special classes t middle u rest) :
    AlgorithmRun initial credit initialΦ ε unused special classes r input u rest := by
  induction first with
  | refl => exact later
  | step step tail ih => exact .step step (ih later)

theorem AlgorithmRun.consumed_extension {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m}
    {xs ys input rest : List ℝ} {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest) :
    ∃ added : List ℝ, ys = added ++ xs ∧ input = added.reverse ++ rest := by
  induction run with
  | refl => exact ⟨[], by simp, by simp⟩
  | step first later ih =>
    obtain ⟨added, same, split⟩ := ih
    cases first with
    | pack r x tail available action b selected bin packed insertion trace next update =>
      refine ⟨added ++ [x], ?_, ?_⟩
      · simpa only [List.append_assoc, List.singleton_append] using same
      · simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append, List.nil_append] using congrArg (List.cons x) split
    | stage | finishStageOne => exact ⟨added, same, split⟩

/-- The result of offering one current item to fill-up. `packed` has
consumed it. `stopped` has reached fill-up's exhaustion condition with the
item still pending, so a caller must continue through the proved handoff.
Both outcomes finish any depleted first stage. This interface does not
by itself assert that fill-up alone packs every remaining item. -/
inductive OneItemResult {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m} {xs : List ℝ}
    (r : Runtime initial credit initialΦ ε unused special classes xs) (x : ℝ) : Type
  | stopped (next : Runtime initial credit initialΦ ε unused special classes xs)
      (run : AlgorithmRun initial credit initialΦ ε unused special classes r [x] next [x])
      (exhausted : Exhausted classes next.prepared.state)
      (normalized : ¬(next.prepared.state.base.table.stage = .one ∧ next.prepared.state.funding.available = ∅))
  | packed (next : Runtime initial credit initialΦ ε unused special classes (x :: xs))
      (run : AlgorithmRun initial credit initialΦ ε unused special classes r [x] next [])
      (normalized : ¬(next.prepared.state.base.table.stage = .one ∧ next.prepared.state.funding.available = ∅))

theorem oneItem_exists {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m} {xs : List ℝ}
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    (r : Runtime initial credit initialΦ ε unused special classes xs) (x : ℝ)
    (nonneg : 0 ≤ x) (within : x ≤ r.prepared.state.base.physical.packing.Φ) (sizeBound : x ≤ 12) :
    Nonempty (OneItemResult r x) := by
  obtain ⟨ys, next, rest, run, terminal, normalized⟩ := finish_from assumptions r [x]
    (by simpa using And.intro nonneg sizeBound) (by simpa using within)
  obtain ⟨added, consumed, split⟩ := run.consumed_extension
  rcases List.append_eq_singleton_iff.mp split.symm with ⟨before, after⟩ | ⟨before, after⟩
  · have empty : added = [] := List.reverse_eq_nil_iff.mp before
    subst added
    simp only [List.nil_append] at consumed
    subst ys
    subst rest
    exact ⟨.stopped next run (terminal.resolve_left (by simp)) normalized⟩
  · have singleton : added = [x] := by
      have reversed := congrArg List.reverse before
      simpa only [List.reverse_reverse, List.reverse_singleton] using reversed
    subst added
    simp only [List.singleton_append] at consumed
    subst ys
    subst rest
    exact ⟨.packed next run normalized⟩

/-- The one-arrival fill-up construction. It receives the current
state, current size and the proved current numerical bounds, and returns
the certified outcome on the singleton input `[x]`. Following arrivals are
not arguments. The global online proof supplies the assumptions and handles
the possible stopping outcome by a causal continuation. -/
noncomputable def advanceOne {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused special : Finset (Fin m)} {classes : Classes m} {xs : List ℝ}
    (assumptions : Assumptions initial credit initialΦ ε unused special classes)
    (r : Runtime initial credit initialΦ ε unused special classes xs) (x : ℝ)
    (nonneg : 0 ≤ x) (within : x ≤ r.prepared.state.base.physical.packing.Φ) (sizeBound : x ≤ 12) :
    OneItemResult r x := Classical.choice (oneItem_exists assumptions r x nonneg within sizeBound)

end BinStretching.FillUpPolicy
