module

public import BinStretching.StartingHeavyBounds

/-! # Matching and quarter transfers do not decrease the volume potential -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem heavyContribution_quarter_zero {m : ℕ} {ε : ℝ} {s : State m} (b : Fin m)
    (quarter : s.tag b = .quarterBig ∨ s.tag b = .quarterOneFive ∨ s.tag b = .quarterTwoFive) :
    heavyContribution ε s b = 0 := by
  rcases quarter with tag | tag | tag <;>
    simp [heavyContribution, tag, Tag.heavyComplete, LowSmall, Tag.smallBin]

theorem heavyContribution_quarter_relabel {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (tags : Partition m) (b : Fin m)
    (quarter : s.tag b = .quarterBig ∨ s.tag b = .quarterOneFive ∨ s.tag b = .quarterTwoFive)
    (completed : tags b = .complete) :
    heavyContribution ε (relabel s tags) b = s.assigned b - (12 + 4 * ε) := by
  apply heavyContribution_not_source b (by simp [relabel, completed, Tag.heavyComplete])
  intro source
  have three := source.top_weight hε
  have four := (contents b).transferred_top_weight hε quarter
  change ((s.virtual b).map (topWeight ε)).sum = 3 at three
  omega

theorem transfer_heavyPotential {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (exactBins : ExactBins s)
    (b : Fin m) (tag : s.tag b = .quarterOneFive) :
    heavyPotential ε s ≤ heavyPotential ε (relabel s (Function.update s.tag b .complete)) := by
  have content := contents b
  rw [tag] at content
  obtain ⟨q, quarter, five⟩ := content
  have volume := five.volume hε quarter
  have assigned := exactBins.assigned_eq_virtual b (by simp [tag, Tag.exactContents])
  apply Finset.sum_le_sum
  intro i _
  by_cases same : i = b
  · subst i
    rw [heavyContribution_quarter_zero b (Or.inr (Or.inl tag)),
      heavyContribution_quarter_relabel hε contents _ b (Or.inr (Or.inl tag)) (by simp)]
    linarith [hε.1, hε.2]
  · exact le_of_eq (heavyContribution_congr i (by simp [relabel, same]) rfl rfl)

theorem matching_heavyPotential {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (exactBins : ExactBins s)
    (a b c : Fin m) (matched : Match s.tag a b c) :
    heavyPotential ε s ≤ heavyPotential ε (relabel s (matchBins s.tag a b c)) := by
  have first : s.tag a = .quarterBig := matched.first
  have second : s.tag b = .quarterBig := matched.second
  have pair : s.tag c = .quarterTwoFive := matched.pair
  have aa := exactBins.assigned_eq_virtual a (by simp [first, Tag.exactContents])
  have ab := exactBins.assigned_eq_virtual b (by simp [second, Tag.exactContents])
  have ac := exactBins.assigned_eq_virtual c (by simp [pair, Tag.exactContents])
  have volume := matched_volume (show Contents ε .quarterBig (s.virtual a) by simpa [first] using contents a)
    (show Contents ε .quarterBig (s.virtual b) by simpa [second] using contents b)
    (show Contents ε .quarterTwoFive (s.virtual c) by simpa [pair] using contents c)
  have point : ∀ i, heavyContribution ε (relabel s (matchBins s.tag a b c)) i =
      heavyContribution ε s i + (if i = a then s.assigned a - (12 + 4 * ε) else 0) +
      (if i = b then s.assigned b - (12 + 4 * ε) else 0) +
      (if i = c then s.assigned c - (12 + 4 * ε) else 0) := by
    intro i
    by_cases ia : i = a
    · subst i
      rw [heavyContribution_quarter_zero a (Or.inl first),
        heavyContribution_quarter_relabel hε contents _ a (Or.inl first) (by
          simp [matchBins, matched.distinct, matched.first_ne_pair])]
      simp [matched.distinct, matched.first_ne_pair]
    by_cases ib : i = b
    · subst i
      rw [heavyContribution_quarter_zero b (Or.inl second),
        heavyContribution_quarter_relabel hε contents _ b (Or.inl second) (by
          simp [matchBins, matched.second_ne_pair])]
      simp [ia, matched.second_ne_pair]
    by_cases ic : i = c
    · subst i
      rw [heavyContribution_quarter_zero c (Or.inr (Or.inr pair)),
        heavyContribution_quarter_relabel hε contents _ c (Or.inr (Or.inr pair)) (by simp [matchBins])]
      simp [ia, ib]
    · have unchanged := heavyContribution_congr (ε := ε) (s := relabel s (matchBins s.tag a b c)) (t := s) i
        (by simp [relabel, matchBins, ia, ib, ic]) rfl rfl
      simp [unchanged, ia, ib, ic]
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => point i)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at total
  change (∑ i, heavyContribution ε s i) ≤ ∑ i, heavyContribution ε (relabel s (matchBins s.tag a b c)) i
  rw [total]
  linarith [hε.2]

end BinStretching.Starting
