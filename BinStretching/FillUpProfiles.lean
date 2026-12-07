module

public import BinStretching.FirstFitReplanning
public import BinStretching.FillUpTypes

/-! # Online completion of a First Fit capacity profile

The next entry is filled from the selected physical bin. Later entries
are harmless placeholders. No future physical choices are required.
-/

@[expose] public section

namespace BinStretching.RuleOne

def nextProfile {n : ℕ} (opened : ℕ) (old : Fin n → ℝ) (current future : ℝ) : Fin n → ℝ :=
  fun i => if i.val < opened then old i else if i.val = opened then current else future

@[simp] theorem nextProfile_past {n : ℕ} (opened : ℕ) (old : Fin n → ℝ) (current future : ℝ)
    (i : Fin n) (past : i.val < opened) : nextProfile opened old current future i = old i := by
  simp [nextProfile, past]

@[simp] theorem nextProfile_next {n : ℕ} (opened : ℕ) (old : Fin n → ℝ) (current future : ℝ)
    (i : Fin n) (next : i.val = opened) : nextProfile opened old current future i = current := by
  simp [nextProfile, next]

theorem nextProfile_lower {n : ℕ} (opened : ℕ) (old : Fin n → ℝ) (current future lower : ℝ)
    (past : ∀ i, i.val < opened → lower ≤ old i) (now : lower ≤ current) (later : lower ≤ future) :
    ∀ i, lower ≤ nextProfile opened old current future i := by
  intro i
  unfold nextProfile
  split_ifs with h <;> first | exact past i h | exact now | exact later

theorem nextProfile_capped_order {n : ℕ} (opened : ℕ) (old : Fin n → ℝ) (current future cap : ℝ)
    (ordered : Monotone (fun i => min (old i) cap)) (top : cap ≤ future)
    (selected : ∀ i, i.val < opened → min (old i) cap ≤ min current cap) :
    Monotone (fun i => min (nextProfile opened old current future i) cap) := by
  intro i j hij
  change min (nextProfile opened old current future i) cap ≤ min (nextProfile opened old current future j) cap
  by_cases hj : j.val < opened
  · have hi : i.val < opened := lt_of_le_of_lt hij hj
    simpa only [nextProfile_past _ _ _ _ _ hi, nextProfile_past _ _ _ _ _ hj] using ordered hij
  · by_cases he : j.val = opened
    · rw [nextProfile_next _ _ _ _ _ he]
      by_cases hi : i.val < opened
      · rw [nextProfile_past _ _ _ _ _ hi]
        exact selected i hi
      · have ie : i.val = opened := by change i.val ≤ j.val at hij; omega
        rw [nextProfile_next _ _ _ _ _ ie]
    · simp only [nextProfile, hj, he, ↓reduceIte, min_eq_right top]
      exact min_le_right _ _

theorem nextProfile_credit {n : ℕ} (opened : ℕ) (capacity credit : Fin n → ℝ)
    (currentCapacity currentCredit future baseline : ℝ)
    (past : ∀ i, baseline ≤ capacity i + credit i)
    (now : baseline ≤ currentCapacity + currentCredit) (later : baseline ≤ future) :
    ∀ i, baseline ≤ nextProfile opened capacity currentCapacity future i +
      nextProfile opened credit currentCredit 0 i := by
  intro i
  unfold nextProfile
  split_ifs <;> first | exact past i | exact now | simpa using later

noncomputable def FFMethod.replanFirstSmall {ε : ℝ} (a : FFMethod ε .firstSmall)
    (hε : Admissible ε) (level credit : ℝ)
    (levelBound : level ≤ 8 - 8 * ε) (creditBound : level - credit ≤ 6 - 6 * ε)
    (creditNonneg : 0 ≤ credit)
    (selected : ∀ i, i.val < a.state.opened → min (a.capacity i) (12 + 4 * ε) ≤
      min (18 - 2 * ε - level) (12 + 4 * ε)) : a.Replan where
  capacity := nextProfile a.state.opened a.capacity (18 - 2 * ε - level) (18 - 2 * ε)
  upper := a.upper
  released := nextProfile a.state.opened a.released credit 0
  capacity_nonneg := nextProfile_lower _ _ _ _ 0 (fun i _ => a.capacity_nonneg i)
    (by linarith [hε.1]) (by linarith [hε.2])
  released_nonneg := nextProfile_lower _ _ _ _ 0 (fun i _ => a.released_nonneg i) creditNonneg le_rfl
  conditions := by
    rcases a.conditions with ⟨hu, hc, hm, hr⟩
    refine ⟨hu, nextProfile_lower _ _ _ _ _ (fun i _ => hc i) (by linarith) (by linarith [hε.2]),
      nextProfile_capped_order _ _ _ _ _ hm (by linarith [hε.2]) selected, ?_⟩
    exact nextProfile_credit _ _ _ _ _ _ _ hr (by linarith) (by linarith [hε.2])
  capacity_fixed := nextProfile_past _ _ _ _
  upper_fixed := fun _ _ => rfl
  released_fixed := nextProfile_past _ _ _ _

noncomputable def FFMethod.replanQuarter {ε : ℝ} (a : FFMethod ε .quarter)
    (hε : Admissible ε) (level credit : ℝ)
    (levelBound : level ≤ 8 - 8 * ε) (creditBound : level - credit ≤ 6 - 6 * ε)
    (creditNonneg : 0 ≤ credit)
    (selected : ∀ i, i.val < a.state.opened → min (a.capacity i) (12 + 4 * ε) ≤
      min (18 - 2 * ε - level) (12 + 4 * ε)) : a.Replan where
  capacity := nextProfile a.state.opened a.capacity (18 - 2 * ε - level) (18 - 2 * ε)
  upper := a.upper
  released := nextProfile a.state.opened a.released credit 0
  capacity_nonneg := nextProfile_lower _ _ _ _ 0 (fun i _ => a.capacity_nonneg i)
    (by linarith [hε.1]) (by linarith [hε.2])
  released_nonneg := nextProfile_lower _ _ _ _ 0 (fun i _ => a.released_nonneg i) creditNonneg le_rfl
  conditions := by
    rcases a.conditions with ⟨hu, hc, hm, hr⟩
    refine ⟨hu, nextProfile_lower _ _ _ _ _ (fun i _ => hc i) (by linarith) (by linarith [hε.2]),
      nextProfile_capped_order _ _ _ _ _ hm (by linarith [hε.2]) selected, ?_⟩
    exact nextProfile_credit _ _ _ _ _ _ _ hr (by linarith) (by linarith [hε.2])
  capacity_fixed := nextProfile_past _ _ _ _
  upper_fixed := fun _ _ => rfl
  released_fixed := nextProfile_past _ _ _ _

noncomputable def FFMethod.replanSecondSmall {ε : ℝ} (a : FFMethod ε .secondSmall)
    (hε : Admissible ε) (level credit : ℝ)
    (levelBound : level ≤ 8 - 8 * ε) (creditNonneg : 0 ≤ credit) : a.Replan where
  capacity := nextProfile a.state.opened a.capacity (18 - 2 * ε - level) (18 - 2 * ε)
  upper := a.upper
  released := nextProfile a.state.opened a.released credit 0
  capacity_nonneg := nextProfile_lower _ _ _ _ 0 (fun i _ => a.capacity_nonneg i)
    (by linarith [hε.1]) (by linarith [hε.2])
  released_nonneg := nextProfile_lower _ _ _ _ 0 (fun i _ => a.released_nonneg i) creditNonneg le_rfl
  conditions := ⟨a.conditions.1, nextProfile_lower _ _ _ _ _ (fun i _ => a.conditions.2.1 i)
    (by linarith) (by linarith [hε.2]), a.conditions.2.2⟩
  capacity_fixed := nextProfile_past _ _ _ _
  upper_fixed := fun _ _ => rfl
  released_fixed := nextProfile_past _ _ _ _

noncomputable def FFMethod.replanEasy {ε : ℝ} (a : FFMethod ε .easy)
    (hε : Admissible ε) (level credit : ℝ)
    (levelBound : level ≤ 6 - 6 * ε) (creditNonneg : 0 ≤ credit) : a.Replan where
  capacity := nextProfile a.state.opened a.capacity (18 - 2 * ε - level) (18 - 2 * ε)
  upper := a.upper
  released := nextProfile a.state.opened a.released credit 0
  capacity_nonneg := nextProfile_lower _ _ _ _ 0 (fun i _ => a.capacity_nonneg i)
    (by linarith [hε.1]) (by linarith [hε.2])
  released_nonneg := nextProfile_lower _ _ _ _ 0 (fun i _ => a.released_nonneg i) creditNonneg le_rfl
  conditions := ⟨a.conditions.1, nextProfile_lower _ _ _ _ _ (fun i _ => a.conditions.2.1 i)
    (by linarith) (by linarith [hε.2]), a.conditions.2.2⟩
  capacity_fixed := nextProfile_past _ _ _ _
  upper_fixed := fun _ _ => rfl
  released_fixed := nextProfile_past _ _ _ _

noncomputable def FFMethod.replanQuarterMinus {ε : ℝ} (a : FFMethod ε .quarterMinus)
    (hε : Admissible ε) (level credit β : ℝ) (betaUpper : β ≤ 6 - 6 * ε)
    (levelBound : level ≤ 8 - 8 * ε) (creditNonneg : 0 ≤ credit)
    (special : a.state.opened % 4 < 3 → level - credit ≤ 6 - 6 * ε)
    (outside : a.state.opened % 4 = 3 → level ≤ β) : a.Replan where
  capacity := nextProfile a.state.opened a.capacity (18 - 2 * ε - level) (18 - 2 * ε)
  upper := nextProfile a.state.opened a.upper (FillUpPolicy.quarterUpper ε β) (FillUpPolicy.quarterUpper ε β)
  released := nextProfile a.state.opened a.released credit 0
  capacity_nonneg := nextProfile_lower _ _ _ _ 0 (fun i _ => a.capacity_nonneg i)
    (by linarith [hε.1]) (by linarith [hε.2])
  released_nonneg := nextProfile_lower _ _ _ _ 0 (fun i _ => a.released_nonneg i) creditNonneg le_rfl
  conditions := by
    have nonneg : 0 ≤ FillUpPolicy.quarterUpper ε β := by
      apply le_min <;> linarith [hε.1, hε.2]
    have upper : FillUpPolicy.quarterUpper ε β ≤ (9 - ε) / 2 := min_le_right _ _
    have three : FillUpPolicy.quarterUpper ε β ≤ (18 - 2 * ε - β) / 3 := min_le_left _ _
    refine ⟨nextProfile_lower _ _ _ _ 0 (fun i _ => a.conditions.1 i) nonneg nonneg, ?_, ?_, ?_, a.conditions.2.2.2.2⟩
    · intro i
      unfold nextProfile
      split_ifs <;> first | exact a.conditions.2.1 i | exact upper
    · intro i hi
      unfold nextProfile
      split_ifs with past now
      · exact a.conditions.2.2.1 i hi
      · have hb := special (now ▸ hi)
        linarith
      · linarith [hε.2]
    · intro i hi
      unfold nextProfile
      split_ifs with past now
      · exact a.conditions.2.2.2.1 i hi
      · have hb := outside (now ▸ hi)
        change 3 * FillUpPolicy.quarterUpper ε β ≤ 18 - 2 * ε - level
        linarith
      · change 3 * FillUpPolicy.quarterUpper ε β ≤ 18 - 2 * ε
        linarith [hε.2]
  capacity_fixed := nextProfile_past _ _ _ _
  upper_fixed := nextProfile_past _ _ _ _
  released_fixed := nextProfile_past _ _ _ _

end BinStretching.RuleOne
