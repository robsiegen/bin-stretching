module

public import BinStretching.StartingFrozen
public import BinStretching.FillUpUseOrder
public import BinStretching.ListInput

/-! # Initial first-use order and remaining-volume account from a real run

These facts supply the initialization data. The physical handoff
reconciles frozen bins with the fill-up removed-bin search.
-/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

noncomputable def removedOrder {m : ℕ} (ε : ℝ) (s : State m) : List (Fin m) :=
  (s.order.filter (fun b => !(s.tag b).fillUpUnused)).map (packingEquiv ε s).symm

theorem removedOrder_mem {m : ℕ} {ε : ℝ} {s : State m} (used : Used s) (b : Fin m) :
    b ∈ removedOrder ε s ↔ b ∉ fillUpUnused ε s := by
  have found : b ∈ removedOrder ε s ↔
      packingEquiv ε s b ∈ s.order ∧ (!(s.tag (packingEquiv ε s b)).fillUpUnused) = true := by
    simp only [removedOrder, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨a, member, eq⟩
      have same : a = packingEquiv ε s b := by rw [← eq]; simp
      simpa only [same] using member
    · intro member
      exact ⟨packingEquiv ε s b, member, (packingEquiv ε s).symm_apply_apply b⟩
  rw [found, used]
  simp only [fillUpUnused, mem_pullBins, unusedBins, selected, Finset.mem_filter, Finset.mem_univ, true_and]
  cases tag : s.tag (packingEquiv ε s b) <;> simp [Tag.fillUpUnused]

noncomputable def Result.initialOrder {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) :
    RuleOne.Controller.InitialOrder (fillUpUnused ε result.final) where
  bins := removedOrder ε result.final
  nodup := (result.history.state.ready.order.1.filter _).map (packingEquiv ε result.final).symm.injective
  members := removedOrder_mem result.history.used

theorem Result.empty_initial {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) :
    (fillUpClasses ε result.final).empty ⊆ fillUpUnused ε result.final := by
  intro b member
  have empty : result.final.tag (packingEquiv ε result.final b) = .empty := by
    simpa [fillUpClasses, FillUpPolicy.Classes.fromAccountingOrder, selected] using member
  apply (mem_pullBins _ _ _).mpr
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, by rw [empty]; rfl⟩

theorem Result.remaining_sizes {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (feasible : ListFeasible m input) : ∀ x ∈ result.remaining, 0 ≤ x ∧ x ≤ 12 := by
  intro x member
  apply feasible.item_bounds
  rw [result.inputSplit]
  exact List.mem_append_right _ member

theorem Result.remaining_volume {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (feasible : ListFeasible m input) : result.remaining.sum ≤ 12 * (m : ℝ) - result.consumed.sum := by
  have total := feasible.volume
  rw [result.inputSplit, List.sum_append] at total
  linarith

theorem Result.remaining_account_nonneg {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (feasible : ListFeasible m input) : 0 ≤ 12 * (m : ℝ) - result.consumed.sum := by
  have nonneg := List.sum_nonneg (fun x member => (result.remaining_sizes feasible x member).1)
  exact nonneg.trans (result.remaining_volume feasible)

end BinStretching.Starting
