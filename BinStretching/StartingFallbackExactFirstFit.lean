module

public import BinStretching.StartingFallbackFirstFit
public import BinStretching.FirstFitExactPhysical

/-! # Exact and unique physical First Fit completion from a fallback state

The fallback interface supplies a local First Fit run and a physical
realization. This stronger interface identifies every physical bin with that
specific local run, so separate feasible continuations can share the same
observed prefix.
-/

@[expose] public section

namespace BinStretching.Starting.Fallback

def ExactFirstFitCompletion {m : ℕ} (ε : ℝ) (s : State m)
    (input : List ℝ) (final : Fin m → List ℝ) : Prop :=
  ∃ added : Fin (firstFitEligible ε s.raw).card → List ℝ,
    FirstFitRun (fun i => 18 - 2 * ε - firstFitInitial ε s.raw i) (fun _ => []) input added ∧
    PackingRun (fun _ => 18 - 2 * ε) s.raw.physical input final ∧
    (∀ i, final (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i) =
      added i ++ s.raw.physical (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i)) ∧
    (∀ b, (∀ i, subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i ≠ b) →
      final b = s.raw.physical b)

theorem Core.firstFitGood_exact {m : ℕ} {ε : ℝ} {past future : List ℝ} {s : State m}
    (core : Core ε past s) (hε : Admissible ε) (support : Supported ε past s)
    (feasible : ListFeasible m (past ++ future)) (good : FirstFitGood ε s.raw) :
    ∃ final, ExactFirstFitCompletion ε s future final ∧
      (∀ b, s.raw.tag b = .frozen → final b = s.raw.physical b) := by
  obtain ⟨added, _, run, _, _⟩ := core.firstFitGood_frozen hε support feasible good
  have active : ∀ i, s.raw.tag (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i) ≠ .frozen := by
    intro i frozen
    have lower := core.ledger.frozen _ frozen
    have bound := (core.ledger.firstFitInitial_bounds i).2
    change s.raw.assigned (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i) ≤ 8 - 8 * ε at bound
    linarith [hε.1]
  have upper : ∀ i, (s.raw.physical (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i)).sum ≤
      firstFitInitial ε s.raw i := by
    intro i
    simpa only [firstFitInitial] using core.ledger.account.2.2 _ (active i)
  obtain ⟨final, physical, locations, outside⟩ := FirstFitRun.physical_exact_from_empty _
    (subsetIndex_injective _ _) (firstFitInitial ε s.raw) run s.raw.physical upper
  refine ⟨final, ⟨added, run, physical, locations, outside⟩, ?_⟩
  intro b frozen
  apply outside b
  intro i same
  exact active i (same.symm ▸ frozen)

theorem ExactFirstFitCompletion.unique {m : ℕ} {ε : ℝ} {s : State m}
    {input : List ℝ} {first second : Fin m → List ℝ}
    (left : ExactFirstFitCompletion ε s input first)
    (right : ExactFirstFitCompletion ε s input second) : first = second := by
  obtain ⟨leftAdded, leftRun, _, leftLocations, leftOutside⟩ := left
  obtain ⟨rightAdded, rightRun, _, rightLocations, rightOutside⟩ := right
  have same := leftRun.unique rightRun
  subst rightAdded
  exact exact_physical_locations_unique _ s.raw.physical leftAdded first second
    leftLocations rightLocations leftOutside rightOutside

theorem ExactFirstFitCompletion.prefix_continuation {m : ℕ} {ε : ℝ} {s : State m}
    {input suffix : List ℝ} {middle final : Fin m → List ℝ}
    (before : ExactFirstFitCompletion ε s input middle)
    (extended : ExactFirstFitCompletion ε s (input ++ suffix) final)
    (upper : ∀ i, (s.raw.physical (subsetIndex s.raw.assigned (firstFitEligible ε s.raw) i)).sum ≤
      firstFitInitial ε s.raw i) :
    PackingRun (fun _ => 18 - 2 * ε) middle suffix final := by
  obtain ⟨beforeAdded, beforeRun, _, beforeLocations, beforeOutside⟩ := before
  obtain ⟨finalAdded, finalRun, _, finalLocations, finalOutside⟩ := extended
  have continuation := beforeRun.prefix_continuation finalRun
  obtain ⟨result, physical, locations, outside⟩ := FirstFitRun.physical_exact _
    (subsetIndex_injective _ _) (firstFitInitial ε s.raw) continuation s.raw.physical middle
    upper beforeLocations beforeOutside
  have same : result = final := exact_physical_locations_unique _ s.raw.physical finalAdded result final
    locations finalLocations outside finalOutside
  simpa only [same] using physical

end BinStretching.Starting.Fallback
