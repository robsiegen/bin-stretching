module

public import BinStretching.PromotionCounter

/-!
# Outside-bin volume over arbitrary intervals

Every newly removed outside bin pays the full threshold during an
interval unless it was already half-full at its start or was removed
early at a stage change. The finite-set proof explicitly counts these
exceptions and uses monotone, per-bin credited volumes.

The controller identifies these sets and proves their bounds: five
initial half-full bins and one forced removal.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

theorem outside_interval_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (removed half forced : Finset ι) (before after : ι → ℝ)
    (threshold : ℝ) (ht : 0 ≤ threshold)
    (hmono : ∀ i, before i ≤ after i)
    (hzero : ∀ i ∈ removed, i ∉ half → before i = 0)
    (hfull : ∀ i ∈ removed, i ∉ forced → threshold ≤ after i) :
    threshold * ((removed.card : ℝ) - (half.card : ℝ) - (forced.card : ℝ)) ≤
      (∑ i, after i) - ∑ i, before i := by
  let paid := removed \ (half ∪ forced)
  have hcard : removed.card ≤ paid.card + half.card + forced.card := by
    have h₁ := Finset.card_le_card_sdiff_add_card (s := removed) (t := half ∪ forced)
    have h₂ := Finset.card_union_le half forced
    dsimp [paid]
    omega
  have hpaid : ∀ i ∈ paid, threshold ≤ after i - before i := by
    intro i hi
    have hm := Finset.mem_sdiff.mp hi
    have he : i ∉ half ∧ i ∉ forced := by
      simpa only [Finset.mem_union, not_or] using hm.2
    rw [hzero i hm.1 he.1, sub_zero]
    exact hfull i hm.1 he.2
  have hs : threshold * (paid.card : ℝ) ≤ ∑ i ∈ paid, (after i - before i) := by
    have hg := Finset.sum_le_sum hpaid
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using hg
  have hall : (∑ i ∈ paid, (after i - before i)) ≤ ∑ i, (after i - before i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ paid)
      (fun i _ _ => sub_nonneg.mpr (hmono i))
  have hc : (removed.card : ℝ) ≤ (paid.card : ℝ) + (half.card : ℝ) + (forced.card : ℝ) :=
    by exact_mod_cast hcard
  have hm := mul_le_mul_of_nonneg_left hc ht
  simp only [Finset.sum_sub_distrib] at hs hall
  nlinarith

/-- Five possible pre-existing half-full outside bins and the one
large-plus stage-change removal cost at most six threshold units. -/
theorem outside_interval_six {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : Admissible ε)
    (removed half forced : Finset ι) (before after : ι → ℝ)
    (hh : half.card ≤ 5) (hf : forced.card ≤ 1)
    (hmono : ∀ i, before i ≤ after i)
    (hzero : ∀ i ∈ removed, i ∉ half → before i = 0)
    (hfull : ∀ i ∈ removed, i ∉ forced → 10 + 6 * ε ≤ after i) :
    (10 + 6 * ε) * ((removed.card : ℝ) - 6) ≤
      (∑ i, after i) - ∑ i, before i := by
  have ht : 0 ≤ 10 + 6 * ε := by linarith [hε.1]
  have hv := outside_interval_volume removed half forced before after (10 + 6 * ε)
    ht hmono hzero hfull
  have hh' : (half.card : ℝ) ≤ 5 := by exact_mod_cast hh
  have hf' : (forced.card : ℝ) ≤ 1 := by exact_mod_cast hf
  have hm := mul_nonneg ht (show 0 ≤ 6 - (half.card : ℝ) - (forced.card : ℝ) by linarith)
  nlinarith

/-- The finite-bin estimate yields the bounded drop needed by the
running-maximum promotion proof. Extra credit from other bins is allowed. -/
theorem outside_interval_score_drop {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : Admissible ε)
    (removed half forced : Finset ι) (before after : ι → ℝ)
    (hh : half.card ≤ 5) (hf : forced.card ≤ 1)
    (hmono : ∀ i, before i ≤ after i)
    (hzero : ∀ i ∈ removed, i ∉ half → before i = 0)
    (hfull : ∀ i ∈ removed, i ∉ forced → 10 + 6 * ε ≤ after i)
    (Vbefore Vafter : ℝ) (outsideBefore outsideAfter : ℕ)
    (hcount : outsideAfter = outsideBefore + removed.card)
    (hcredit : (∑ i, after i) - (∑ i, before i) ≤ Vafter - Vbefore) :
    Vbefore / (10 + 6 * ε) - (outsideBefore : ℝ) - 6 ≤
      Vafter / (10 + 6 * ε) - (outsideAfter : ℝ) := by
  have hv := (outside_interval_six hε removed half forced before after hh hf hmono hzero hfull).trans hcredit
  have ht : 0 < 10 + 6 * ε := by linarith [hε.1]
  have hn : (removed.card : ℝ) - 6 ≤ (Vafter - Vbefore) / (10 + 6 * ε) :=
    (le_div_iff₀ ht).mpr (by nlinarith)
  have hc : (outsideAfter : ℝ) = (outsideBefore : ℝ) + (removed.card : ℝ) :=
    by exact_mod_cast hcount
  rw [sub_div] at hn
  linarith

end BinStretching
