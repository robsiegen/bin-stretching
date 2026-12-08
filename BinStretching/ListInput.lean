module

public import BinStretching.FirstFitContinuation
public import BinStretching.VolumeAccounting

/-!
# Connecting finite input lists to offline feasibility

List positions are item identities, so equal-sized items are not merged.
The final theorem derives the continuation's size and volume assumptions
from an actual offline packing of the complete input.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

/-- Offline feasibility for an arrival list, still with capacity 12.
`Fin xs.length` supplies a different item identity for every position.
All sizes are strictly positive, and equal sizes retain their full multiplicity.
The order in `xs` is the order in which the online algorithm receives them. -/
def ListFeasible (m : ℕ) (xs : List ℝ) : Prop :=
  Feasible m (fun i : Fin xs.length => xs.get i)

theorem ListFeasible.volume {m : ℕ} {xs : List ℝ} (h : ListFeasible m xs) :
    xs.sum ≤ 12 * (m : ℝ) := by
  have hv := h.total_size_le
  simpa only [← List.sum_ofFn, List.ofFn_get] using hv

theorem ListFeasible.item_bounds {m : ℕ} {xs : List ℝ} (h : ListFeasible m xs)
    (x : ℝ) (hx : x ∈ xs) : 0 ≤ x ∧ x ≤ 12 := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
  constructor
  · simpa only [hi] using (h.1 i).le
  · simpa only [hi] using h.item_le_twelve i

/-- A precise finite-input version of `thm:ffcase`. The prefix is already
packed into the three groups. The other ignored group satisfies the
paper's two-exception condition. Feasibility concerns the whole input,
and the top budget concerns the whole continuation. No successful future
packing is included among the assumptions.

The partition is an explicit hypothesis of this local lemma. This is a
continuation component, not the top-level online theorem. `firstFit_case`
in `MaximumThreat.lean` supplies the top budget from an attained maximum
over feasible continuations. -/
theorem firstFit_case_from_feasible {v r : ℕ} {ε : ℝ} (hε : Admissible ε)
    (α : ℝ) (hα : 0 < α) (m f : ℕ) (hcount : m = f + r + v)
    (heavy : ℝ) (hheavy : (12 + α) * (f : ℝ) ≤ heavy)
    (other : Fin r → ℝ) (hother : ∀ i, 8 - 8 * ε < other i)
    (hexceptions : (Finset.univ.filter (fun i => other i ≤ 9 - ε)).card ≤ 2)
    (hthreshold : (3 + ε) / (3 + ε + α) * (m : ℝ) + 4 ≤ (f : ℝ))
    (initial : Fin v → ℝ) (hinitial : ∀ i, 0 ≤ initial i)
    (hmax : ∀ i, initial i ≤ 8 - 8 * ε) (horder : Antitone initial)
    (arrivedItems xs : List ℝ) (hfeas : ListFeasible m (arrivedItems ++ xs))
    (hprefix : arrivedItems.sum = heavy + (∑ i, other i) + ∑ i, initial i)
    (htop : topCount ε xs ≤ (lowBins ε initial).card) :
    ∃ final,
      FirstFitRun (fun i => 18 - 2 * ε - initial i) (fun _ => []) xs final ∧
      (∀ i, initial i + (final i).sum ≤ 18 - 2 * ε) ∧
      heavy + (∑ i, other i) + (∑ i, (initial i + (final i).sum)) = (arrivedItems ++ xs).sum := by
  have hsize : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 12 := by
    intro x hx
    exact hfeas.item_bounds x (List.mem_append_right arrivedItems hx)
  have hv := hfeas.volume
  rw [List.sum_append, hprefix] at hv
  have hreach : FirstFitReachable (fun i => 18 - 2 * ε - initial i) (fun _ => []) :=
    FirstFitReachable.empty
  obtain ⟨final, hrun⟩ := firstFit_good_situation_continuation hε α hα m f r hcount
    heavy (∑ i, other i) hheavy (ignored_bins_bound hε other hother hexceptions)
    hthreshold initial hinitial hmax horder (fun _ => []) hreach xs hsize
    (by simpa using hv) (by simpa [topCount] using htop)
  refine ⟨final, hrun, hrun.online_capacity hε initial hmax hreach, ?_⟩
  have hconserve := hrun.volume initial
  simp only [List.sum_nil, add_zero] at hconserve
  rw [List.sum_append, hprefix, hconserve]
  ring

end BinStretching
