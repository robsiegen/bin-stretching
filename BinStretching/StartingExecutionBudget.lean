module

public import BinStretching.FillUpQuotaCounts
public import BinStretching.StartingFillUpConservation
public import BinStretching.StartingClassWeights

/-! # Actual fill-up bins and weights share the starting residual budget -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
open FillUpPolicy RuleOne.Controller
attribute [local instance] Classical.propDecidable

theorem Result.live_source_count {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) :
    (result.liveCredit hε).sources.card = tagCount result.final.tag .quarterOneFive := by
  rw [result.liveCredit_sources_card hε]
  simp [Result.orderedCredit, reindexCredit, Result.credit, initialCredit, selected_card, tagCount]

theorem unused_sources_heavy_bound {m : ℕ} (s : State m) :
    (unusedBins s).card + tagCount s.tag .quarterOneFive + count s.tag Tag.heavyComplete ≤ m := by
  rw [unusedBins, selected_card]
  simp only [tagCount, count, ← Finset.sum_add_distrib]
  have point (b : Fin m) :
      (if (s.tag b).fillUpUnused then 1 else 0) + (if s.tag b == .quarterOneFive then 1 else 0) +
        (if (s.tag b).heavyComplete then 1 else 0) ≤ 1 := by
    cases s.tag b <;> decide
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun b _ => point b)

theorem Result.source_bin_budget {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) :
    (liveUnused ε result.final).card + (result.liveCredit hε).sources.card +
      count result.final.tag Tag.heavyComplete ≤ m := by
  rw [liveUnused_card, result.live_source_count hε]
  simpa only [fillUpUnused, card_pullBins] using unused_sources_heavy_bound result.final

theorem Result.source_residual_weight {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) :
    4 * (result.liveCredit hε).sources.card ≤
      ∑ b, if (result.final.tag b).heavyComplete then 0 else
        ((result.final.physical b).map (largeWeight ε)).sum := by
  rw [result.live_source_count hε]
  simp only [tagCount, count, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  by_cases source : result.final.tag b = .quarterOneFive
  · have weight := Contents.large_units hε result.history.state.ready.contents (result.large_weight_invariant hε) b
    rw [← result.physical_bin_weights hε _ (Or.inr rfl) b] at weight
    simpa [source, Tag.largeUnits, Tag.heavyComplete] using weight
  · simp [source]

theorem Result.fillUp_bin_budget {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder) :
    (∑ k, fill.final.prepared.state.layout.methods.binCharge k) + (result.liveCredit hε).sources.card +
      count result.final.tag Tag.heavyComplete ≤ m := by
  have bins := fill.bin_charge_budget
  have initial := result.source_bin_budget hε
  omega

theorem Result.fillUp_weight_budget {m : ℕ} {ε : ℝ} {input future : List ℝ}
    (result : Starting.Result m ε input) (hε : Admissible ε) (initialΦ : ℝ)
    (fill : FillUpPolicy.Result (liveInitial ε result.final) (result.liveCredit hε)
      initialΦ ε (liveUnused ε result.final) (liveClasses ε result.final) future result.liveOrder)
    (feasible : ListFeasible m (result.consumed ++ future)) :
    (∑ k, fill.final.prepared.state.layout.methods.largeCharge k) + (result.liveCredit hε).sources.card +
      count result.final.tag Tag.heavyComplete ≤ m := by
  have methods := fill.large_charge_budget
  have sources := result.source_residual_weight hε
  have total := result.residual_large_weight hε feasible
  omega

end BinStretching.Starting
