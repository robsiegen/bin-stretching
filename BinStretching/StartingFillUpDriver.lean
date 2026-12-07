module

public import BinStretching.StartingAnyFillUpHandoff

/-! # The counted-volume transition invokes the concrete fill-up driver

Only unfrozen bins are indexed. Capacity searches use assigned starting
loads; the physical realization retains all original items in their bins.
Exhaustion remains an explicit outcome, not a hypothesis concealed in a
completion statement.
-/

@[expose] public section

namespace BinStretching.Starting

noncomputable def Result.toFillUp {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε result.final) :
    FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      (12 * (m : ℝ) - result.consumed.sum) ε (liveUnused ε result.final) (liveClasses ε result.final)
      result.remaining result.liveOrder :=
  FillUpPolicy.fillUp _ _ _ _ _ _ _ hε (result.live_geometry hε) (result.live_capacity hε)
    result.live_empty_initial (result.remaining_account_nonneg feasible) (result.live_budget hε trigger)
    (result.remaining_sizes feasible) (result.remaining_volume feasible) result.liveOrder

/-- Physical realization of the particular fill-up result, including its exact bin assignments. -/
structure FillUpHandoff {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε result.final) where
  physical : Fin m → List ℝ
  execution : PackingRun (fun _ => 18 - 2 * ε) result.final.physical
    (result.toFillUp hε feasible trigger).consumed.reverse physical
  locations : ∀ i, physical (liveAddress ε result.final i) =
    (result.toFillUp hε feasible trigger).final.prepared.state.base.physical.packing.bins i ++
      result.final.physical (liveAddress ε result.final i)
  frozen : ∀ b, result.final.tag b = .frozen → physical b = result.final.physical b

/-- The particular-driver interface reuses the general physical handoff. -/
def FillUpHandoff.toAny {m : ℕ} {ε : ℝ} {input : List ℝ}
    {result : Result m ε input} {hε : Admissible ε} {feasible : ListFeasible m input}
    {trigger : Trigger ε result.final} (handoff : FillUpHandoff result hε feasible trigger) :
    AnyFillUpHandoff result hε (result.toFillUp hε feasible trigger) := by
  refine ⟨handoff.physical, handoff.execution, handoff.locations, ?_⟩
  intro b absent
  apply handoff.frozen b
  by_contra active
  obtain ⟨i, same⟩ := liveIndex_covers ε result.final ((packingEquiv ε result.final).symm b)
    (by simpa using active)
  apply absent i
  change packingEquiv ε result.final (liveIndex ε result.final i) = b
  rw [same, Equiv.apply_symm_apply]

theorem Result.handoff_exists {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε result.final) : Nonempty (FillUpHandoff result hε feasible trigger) := by
  obtain ⟨handoff⟩ := result.any_handoff_exists hε (result.toFillUp hε feasible trigger)
  exact ⟨⟨handoff.physical, handoff.execution, handoff.locations, handoff.frozen⟩⟩


noncomputable def Result.handoff {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (feasible : ListFeasible m input)
    (trigger : Trigger ε result.final) : FillUpHandoff result hε feasible trigger :=
  Classical.choice (result.handoff_exists hε feasible trigger)

theorem FillUpHandoff.full_execution {m : ℕ} {ε : ℝ} {input : List ℝ}
    {result : Result m ε input} {hε : Admissible ε} {feasible : ListFeasible m input}
    {trigger : Trigger ε result.final} (handoff : FillUpHandoff result hε feasible trigger) :
    PackingRun (fun _ => 18 - 2 * ε) (fun _ => [])
      (result.consumed ++ (result.toFillUp hε feasible trigger).consumed.reverse) handoff.physical :=
  handoff.toAny.full_execution

theorem FillUpHandoff.input_conserved {m : ℕ} {ε : ℝ} {input : List ℝ}
    {result : Result m ε input} {hε : Admissible ε} {feasible : ListFeasible m input}
    {trigger : Trigger ε result.final} (handoff : FillUpHandoff result hε feasible trigger) :
    input = (result.consumed ++ (result.toFillUp hε feasible trigger).consumed.reverse) ++
      (result.toFillUp hε feasible trigger).remaining := by
  exact result.inputSplit.trans handoff.toAny.input_conserved

theorem FillUpHandoff.guarantees {m : ℕ} {ε : ℝ} {input : List ℝ}
    {result : Result m ε input} {hε : Admissible ε} {feasible : ListFeasible m input}
    {trigger : Trigger ε result.final} (handoff : FillUpHandoff result hε feasible trigger) :
    (Starting.items handoff.physical).Perm
      (result.consumed ++ (result.toFillUp hε feasible trigger).consumed.reverse) ∧
    (∀ b, (handoff.physical b).sum ≤ 18 - 2 * ε) ∧
    (∀ b x, x ∈ handoff.physical b → 0 ≤ x) :=
  handoff.toAny.guarantees


theorem FillUpHandoff.complete_if_finished {m : ℕ} {ε : ℝ} {input : List ℝ}
    {result : Result m ε input} {hε : Admissible ε} {feasible : ListFeasible m input}
    {trigger : Trigger ε result.final} (handoff : FillUpHandoff result hε feasible trigger)
    (finished : (result.toFillUp hε feasible trigger).remaining = []) :
    PackingRun (fun _ => 18 - 2 * ε) (fun _ => []) input handoff.physical ∧
      (Starting.items handoff.physical).Perm input ∧
      (∀ b, (handoff.physical b).sum ≤ 18 - 2 * ε) ∧
      (∀ b x, x ∈ handoff.physical b → 0 ≤ x) := by
  have split := handoff.input_conserved
  rw [finished, List.append_nil] at split
  simpa only [← split] using And.intro handoff.full_execution handoff.guarantees

end BinStretching.Starting
