module

public import BinStretching.FillUpPhysicalContinuation
public import BinStretching.ExactPhysicalProjection

/-! # Exact physical continuation between arbitrary fill-up runtimes

Administrative stage and promotion operations leave physical bins unchanged.
Each packing operation inserts the current item in its selected physical bin.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller Starting

section
variable {m v : ℕ} {initial : Fin v → ℝ} {credit : InitialCredit v}
  {initialΦ ε : ℝ} {unused special : Finset (Fin v)} {classes : Classes v}

noncomputable def Runtime.physical {xs : List ℝ}
    (r : Runtime initial credit initialΦ ε unused special classes xs)
    (index : Fin v ↪ Fin m) (base : Fin m → List ℝ) : Fin m → List ℝ :=
  projectPhysical index base r.prepared.state.base.physical.packing.bins

theorem AlgorithmRun.physical_continuation {xs ys input rest : List ℝ}
    {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t rest)
    (hε : Admissible ε) (capacity : ∀ b, initial b ≤ 18 - 2 * ε)
    (index : Fin v ↪ Fin m) (base : Fin m → List ℝ)
    (upper : ∀ i, (base (index i)).sum ≤ initial i)
    (nonneg : ∀ x ∈ input, 0 ≤ x) :
    ∃ packed, input = packed ++ rest ∧
      PackingRun (fun _ => 18 - 2 * ε) (r.physical index base) packed (t.physical index base) := by
  induction run with
  | refl => exact ⟨[], rfl, .nil _⟩
  | @step xs ys zs r t u input middle rest first later ih =>
    cases first with
    | pack r x tail available action b selected bin packed insertion trace next update =>
      obtain ⟨used, split, physicalRun⟩ := ih (fun y member => nonneg y (List.mem_cons_of_mem _ member))
      have same : next.physical index base = Function.update (r.physical index base) (index b)
          (x :: r.physical index base (index b)) := by
        unfold Runtime.physical
        rw [update.1, insertion]
        exact projectPhysical_insert index base _ b x
      have fits : (r.physical index base (index b)).sum + x ≤ 18 - 2 * ε := by
        have bound := (next.guarantees hε capacity).capacity b
        rw [update.1, insertion] at bound
        simp only [CreditedPacking.put, Function.update_self, List.sum_cons] at bound
        simp only [Runtime.physical, projectPhysical_locations, List.sum_append]
        linarith [upper b]
      refine ⟨x :: used, by simp only [List.cons_append, split], ?_⟩
      rw [same] at physicalRun
      exact .cons (index b) x (nonneg x (by simp)) fits physicalRun
    | stage r x tail available action selected notPacking events eventSpec changed packing later trace next update =>
      obtain ⟨used, split, physicalRun⟩ := ih nonneg
      have same : next.physical index base = r.physical index base := by
        unfold Runtime.physical
        rw [update.1, packing]
      exact ⟨used, split, same ▸ physicalRun⟩
    | finishStageOne r input stage noSources events eventSpec changed packing later trace next update =>
      obtain ⟨used, split, physicalRun⟩ := ih nonneg
      have same : next.physical index base = r.physical index base := by
        unfold Runtime.physical
        rw [update.1, packing]
      exact ⟨used, split, same ▸ physicalRun⟩

theorem AlgorithmRun.physical_finished {xs ys input : List ℝ}
    {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t [])
    (hε : Admissible ε) (capacity : ∀ b, initial b ≤ 18 - 2 * ε)
    (index : Fin v ↪ Fin m) (base : Fin m → List ℝ)
    (upper : ∀ i, (base (index i)).sum ≤ initial i) (nonneg : ∀ x ∈ input, 0 ≤ x) :
    PackingRun (fun _ => 18 - 2 * ε) (r.physical index base) input (t.physical index base) := by
  obtain ⟨packed, split, physicalRun⟩ := run.physical_continuation hε capacity index base upper nonneg
  simp only [List.append_nil] at split
  rw [split]
  exact physicalRun

theorem AlgorithmRun.physical_waiting {xs ys input : List ℝ}
    {r : Runtime initial credit initialΦ ε unused special classes xs}
    {t : Runtime initial credit initialΦ ε unused special classes ys}
    (run : AlgorithmRun initial credit initialΦ ε unused special classes r input t input)
    (hε : Admissible ε) (capacity : ∀ b, initial b ≤ 18 - 2 * ε)
    (index : Fin v ↪ Fin m) (base : Fin m → List ℝ)
    (upper : ∀ i, (base (index i)).sum ≤ initial i) (nonneg : ∀ x ∈ input, 0 ≤ x) :
    t.physical index base = r.physical index base := by
  obtain ⟨packed, split, physicalRun⟩ := run.physical_continuation hε capacity index base upper nonneg
  have empty : packed = [] := by have := congrArg List.length split; simp only [List.length_append] at this; simpa using (show packed.length = 0 by omega)
  subst packed
  have nil_unique : ∀ {a b : Fin m → List ℝ}, PackingRun (fun _ => 18 - 2 * ε) a [] b → b = a := by
    intro a b execution
    cases execution
    rfl
  exact nil_unique physicalRun

end
end BinStretching.FillUpPolicy
