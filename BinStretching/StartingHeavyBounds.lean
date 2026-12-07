module

public import BinStretching.StartingHeavyPotential

/-! # Summing the heavy-bin potential -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem sum_tag_weight {m : ℕ} (s : Partition m) (p : Tag → Bool) (r : ℝ) :
    (∑ b, if p (s b) then r else 0) = (count s p : ℝ) * r := by
  simp only [count, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : p (s b) = true <;> simp [h]

theorem heavyPotential_complete_lower {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε) :
    heavyPotential ε s ≤
      (∑ b, if (s.tag b).heavyComplete then s.assigned b else 0) -
      (count s.tag Tag.heavyComplete : ℝ) * (12 + 4 * ε) := by
  have point : ∀ b, heavyContribution ε s b ≤
      (if (s.tag b).heavyComplete then s.assigned b else 0) -
      (if (s.tag b).heavyComplete then 12 + 4 * ε else 0) := by
    intro b
    by_cases heavy : (s.tag b).heavyComplete = true
    · simp only [heavy, ite_true]; exact heavyContribution_complete_upper b heavy
    · have tag : (s.tag b).heavyComplete = false := Bool.eq_false_iff.mpr heavy
      simp only [heavyContribution, tag, Bool.false_eq_true, ite_false, sub_zero]
      split_ifs <;> linarith [hε.1]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun b _ => point b)
  simpa only [Finset.sum_sub_distrib, sum_tag_weight, heavyPotential] using total

theorem HeavyVolumeInvariant.assigned_lower {m : ℕ} {ε : ℝ} {s : State m}
    (before : HeavyVolumeInvariant ε s) (hε : Admissible ε) (low : 0 < count s.tag Tag.lowStart) :
    (count s.tag Tag.heavyComplete : ℝ) * (12 + 4 * ε) - 2 * (12 + 4 * ε) ≤
      ∑ b, if (s.tag b).heavyComplete then s.assigned b else 0 := by
  have lower := before low
  have upper := heavyPotential_complete_lower (s := s) hε
  linarith

theorem heavyPotential_reset {m : ℕ} {ε : ℝ} {s : State m} (hε : Admissible ε)
    (heavy : ∀ b, (s.tag b).heavyComplete = true → 12 + 4 * ε ≤ s.assigned b)
    (few : (Finset.univ.filter (LowSmall ε s)).card ≤ 2) :
    -2 * (12 + 4 * ε) ≤ heavyPotential ε s := by
  have point : ∀ b, (if LowSmall ε s b then -(12 + 4 * ε) else 0) ≤ heavyContribution ε s b := by
    intro b
    by_cases complete : (s.tag b).heavyComplete = true
    · have nonneg := heavyContribution_complete_nonneg b complete (heavy b complete)
      split_ifs <;> linarith [hε.1]
    · have tag : (s.tag b).heavyComplete = false := Bool.eq_false_iff.mpr complete
      rw [heavyContribution_not_complete b tag]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun b _ => point b)
  have eq : (∑ b, if LowSmall ε s b then -(12 + 4 * ε) else 0) =
      ((Finset.univ.filter (LowSmall ε s)).card : ℝ) * -(12 + 4 * ε) := by
    rw [← Finset.sum_filter]
    simp
  rw [eq] at total
  have card : ((Finset.univ.filter (LowSmall ε s)).card : ℝ) ≤ 2 := by exact_mod_cast few
  have positive : 0 ≤ 12 + 4 * ε := by linarith [hε.1]
  change -2 * (12 + 4 * ε) ≤ ∑ b, heavyContribution ε s b
  nlinarith

theorem initial_heavyVolume (ε : ℝ) (m : ℕ) : HeavyVolumeInvariant ε (initial m) := by
  intro low
  simp [initial, count, Tag.lowStart] at low

end BinStretching.Starting
