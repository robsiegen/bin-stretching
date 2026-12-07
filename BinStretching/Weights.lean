module

public import BinStretching.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Starting-phase item weights

The definitions below are the three rows of the item-type table in
`introduction.tex`. Endpoints belong to the interval on their left.
The two small intervals share the algorithmic type but have different top
weights. The weight functions therefore use the table's numerical thresholds
directly. `bigHalfWeight` records half of the always-even big weight.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators
noncomputable section

/-- The closed interval on which the paper's elementary estimates are uniform.
The final algorithm uses the smaller range `ε < -5 + 2 * sqrt (19/3)`. -/
def Admissible (ε : ℝ) : Prop := 1 / 33 ≤ ε ∧ ε ≤ 1 / 30

def topWeight (ε x : ℝ) : ℕ :=
  if x ≤ 3 - 3 * ε then 0 else
  if x ≤ 5 + ε then 1 else
  if x ≤ 9 - ε then 2 else
  if x ≤ 10 + 6 * ε then 3 else 4

def bigHalfWeight (ε x : ℝ) : ℕ :=
  if x ≤ 5 + ε then 0 else if x ≤ 9 - ε then 1 else 2

def bigWeight (ε x : ℝ) : ℕ := 2 * bigHalfWeight ε x

def largeHalfWeight (ε x : ℝ) : ℕ :=
  if x ≤ 6 - 2 * ε then 0 else if x ≤ 6 + 2 * ε then 1 else 2

def largeWeight (ε x : ℝ) : ℕ := 2 * largeHalfWeight ε x

theorem topWeight_zero {ε : ℝ} (hε : Admissible ε) : topWeight ε 0 = 0 := by
  have : (0 : ℝ) ≤ 3 - 3 * ε := by linarith [hε.2]
  simp [topWeight, this]

theorem bigHalfWeight_zero {ε : ℝ} (hε : Admissible ε) :
    bigHalfWeight ε 0 = 0 := by
  have : (0 : ℝ) ≤ 5 + ε := by linarith [hε.1]
  simp [bigHalfWeight, this]

theorem largeHalfWeight_zero {ε : ℝ} (hε : Admissible ε) :
    largeHalfWeight ε 0 = 0 := by
  have : (0 : ℝ) ≤ 6 - 2 * ε := by linarith [hε.2]
  simp [largeHalfWeight, this]

/-- The strict density estimate used in `lem:threats`. -/
theorem topWeight_density {ε x : ℝ} (hε : Admissible ε) (hx : 0 < x) :
    (topWeight ε x : ℝ) < 5 * x / 12 := by
  unfold topWeight
  split_ifs <;> norm_num <;> linarith [hε.1, hε.2]

/-- Half of the big weight has density strictly below `1/4`. -/
theorem bigHalfWeight_density {ε x : ℝ} (hε : Admissible ε) (hx : 0 < x) :
    (bigHalfWeight ε x : ℝ) < x / 4 := by
  unfold bigHalfWeight
  split_ifs <;> norm_num <;> linarith [hε.1, hε.2]

/-- Sum a strict pointwise density bound, including the all-zero case.
The strictly positive budget makes the conclusion strict even for no items. -/
theorem sum_weight_lt_of_density {ι : Type*} [Fintype ι]
    (w : ℝ → ℕ) (d B : ℝ) (hd : 0 < d) (hB : 0 < B)
    (hzero : w 0 = 0) (hpos : ∀ x, 0 < x → (w x : ℝ) < d * x)
    (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (hcap : ∑ i, s i ≤ B) :
    (∑ i, (w (s i) : ℝ)) < d * B := by
  classical
  by_cases hz : ∀ i, s i = 0
  · simp [hz, hzero, mul_pos hd hB]
  · push Not at hz
    obtain ⟨j, hj⟩ := hz
    have hp : 0 < s j := lt_of_le_of_ne (hs j) (Ne.symm hj)
    have hsum : (∑ i, (w (s i) : ℝ)) < ∑ i, d * s i := by
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hi : s i = 0
        · simp [hi, hzero]
        · exact le_of_lt (hpos _ (lt_of_le_of_ne (hs i) (Ne.symm hi)))
      · exact ⟨j, Finset.mem_univ _, hpos _ hp⟩
    rw [← Finset.mul_sum] at hsum
    exact lt_of_lt_of_le hsum (mul_le_mul_of_nonneg_left hcap (le_of_lt hd))

/-- Every offline bin has top weight at most four. -/
theorem topWeight_bin_le {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε : Admissible ε) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hcap : ∑ i, s i ≤ 12) : ∑ i, topWeight ε (s i) ≤ 4 := by
  have h := sum_weight_lt_of_density (topWeight ε) (5 / 12) 12
    (by norm_num) (by norm_num) (topWeight_zero hε)
    (fun x hx => by convert topWeight_density hε hx using 1; ring) s hs hcap
  have h' : (∑ i, topWeight ε (s i) : ℕ) < 5 := by
    exact_mod_cast (show (∑ i, (topWeight ε (s i) : ℝ)) < 5 by norm_num at h ⊢; exact h)
  omega

/-- Every offline bin has big weight at most four; its parity matters. -/
theorem bigWeight_bin_le {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε : Admissible ε) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hcap : ∑ i, s i ≤ 12) : ∑ i, bigWeight ε (s i) ≤ 4 := by
  have h := sum_weight_lt_of_density (bigHalfWeight ε) (1 / 4) 12
    (by norm_num) (by norm_num) (bigHalfWeight_zero hε)
    (fun x hx => by convert bigHalfWeight_density hε hx using 1; ring) s hs hcap
  have h' : (∑ i, bigHalfWeight ε (s i) : ℕ) < 3 := by
    exact_mod_cast (show (∑ i, (bigHalfWeight ε (s i) : ℝ)) < 3 by norm_num at h ⊢; exact h)
  simp only [bigWeight, ← Finset.mul_sum]
  omega

/-- Two distinct items together use at most the entire bin capacity. -/
theorem pair_size_le {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hcap : ∑ i, s i ≤ 12) {i j : ι} (hij : i ≠ j) :
    s i + s j ≤ 12 := by
  classical
  have hsub : (∑ k ∈ ({i, j} : Finset ι), s k) ≤ ∑ k, s k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => hs k)
  simpa [hij] using hsub.trans hcap

/-- Every offline bin has large weight at most four. If a large item is
present, no other positive-large-weight item fits; otherwise at most two
half items fit. This is the combinatorial part of `lem:threats`. -/
theorem largeWeight_bin_le {ι : Type*} [Fintype ι] {ε : ℝ}
    (hε : Admissible ε) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hcap : ∑ i, s i ≤ 12) : ∑ i, largeWeight ε (s i) ≤ 4 := by
  classical
  by_cases hall : ∀ i, s i ≤ 6 + 2 * ε
  · let w : ℝ → ℕ := fun x => if x ≤ 6 - 2 * ε then 0 else 1
    have hwzero : w 0 = 0 := by
      have h : (0 : ℝ) ≤ 6 - 2 * ε := by linarith [hε.2]
      simp [w, h]
    have hwdensity : ∀ x, 0 < x → (w x : ℝ) < (1 / 4) * x := by
      intro x hx
      dsimp [w]
      split_ifs <;> norm_num <;> linarith [hε.2]
    have h := sum_weight_lt_of_density w (1 / 4) 12
      (by norm_num) (by norm_num) hwzero hwdensity s hs hcap
    have h' : (∑ i, w (s i) : ℕ) < 3 := by
      exact_mod_cast (show (∑ i, (w (s i) : ℝ)) < 3 by norm_num at h ⊢; exact h)
    have heq : ∀ i, largeHalfWeight ε (s i) = w (s i) := by
      intro i
      simp [largeHalfWeight, w, hall i]
    simp only [largeWeight, heq, ← Finset.mul_sum]
    omega
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hother : ∀ i, i ≠ j → largeHalfWeight ε (s i) = 0 := by
      intro i hij
      have hpair := pair_size_le hs hcap hij
      have hi : s i ≤ 6 - 2 * ε := by linarith
      simp [largeHalfWeight, hi]
    have hjlo : ¬s j ≤ 6 - 2 * ε := by linarith [hε.1]
    have hsum : ∑ i, largeHalfWeight ε (s i) = 2 := by
      rw [Finset.sum_eq_single j]
      · simp [largeHalfWeight, hjlo, not_le.mpr hj]
      · intro i _ hij
        exact hother i hij
      · simp
    simp only [largeWeight, ← Finset.mul_sum, hsum]
    norm_num

/-- Lift a bound for one offline bin to an entire feasible input. -/
theorem total_weight_le_of_bin_bound {ι : Type*} [Fintype ι] {m : ℕ}
    {s : ι → ℝ} (h : Feasible m s) (w : ℝ → ℕ) (hzero : w 0 = 0)
    (hbin : ∀ t : ι → ℝ, (∀ i, 0 ≤ t i) → (∑ i, t i) ≤ 12 →
      (∑ i, w (t i)) ≤ 4) : (∑ i, w (s i)) ≤ 4 * m := by
  classical
  obtain ⟨hs, a, ha⟩ := h
  have hb (b : Fin m) : binSum a (fun i => w (s i)) b ≤ 4 := by
    have hmask : ∀ i, 0 ≤ (if a i = b then s i else 0) := by
      intro i
      split_ifs <;> simp_all
    have hw := hbin (fun i => if a i = b then s i else 0) hmask (ha b)
    simpa only [binSum, apply_ite w, hzero] using hw
  rw [← sum_binSum a (fun i => w (s i))]
  calc
    ∑ b, binSum a (fun i => w (s i)) b ≤ ∑ _b : Fin m, 4 :=
      Finset.sum_le_sum fun b _ => hb b
    _ = 4 * m := by simp [Nat.mul_comm]

/-- Top-weight instance of `lem:threats`. -/
theorem Feasible.topWeight_le {ι : Type*} [Fintype ι] {m : ℕ} {s : ι → ℝ}
    (h : Feasible m s) {ε : ℝ} (hε : Admissible ε) :
    (∑ i, topWeight ε (s i)) ≤ 4 * m :=
  total_weight_le_of_bin_bound h (topWeight ε) (topWeight_zero hε)
    (topWeight_bin_le hε)

/-- Big-weight instance of `lem:threats`. -/
theorem Feasible.bigWeight_le {ι : Type*} [Fintype ι] {m : ℕ} {s : ι → ℝ}
    (h : Feasible m s) {ε : ℝ} (hε : Admissible ε) :
    (∑ i, bigWeight ε (s i)) ≤ 4 * m :=
  total_weight_le_of_bin_bound h (bigWeight ε) (by simp [bigWeight, bigHalfWeight_zero hε])
    (bigWeight_bin_le hε)

/-- Large-weight instance of `lem:threats`. -/
theorem Feasible.largeWeight_le {ι : Type*} [Fintype ι] {m : ℕ} {s : ι → ℝ}
    (h : Feasible m s) {ε : ℝ} (hε : Admissible ε) :
    (∑ i, largeWeight ε (s i)) ≤ 4 * m :=
  total_weight_le_of_bin_bound h (largeWeight ε)
    (by simp [largeWeight, largeHalfWeight_zero hε]) (largeWeight_bin_le hε)

end
end BinStretching
