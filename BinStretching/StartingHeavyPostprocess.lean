module

public import BinStretching.StartingHeavyMatching

/-! # The heavy-volume potential survives all postprocessing -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem Normalization.heavyPotential_mono {m : ℕ} {ε : ℝ} {tags target : Partition m}
    (run : Normalization tags target) (hε : Admissible ε) (s : State m) (eq : s.tag = tags)
    (contents : ContentsInvariant ε s) (exactBins : ExactBins s) :
    heavyPotential ε s ≤ heavyPotential ε (relabel s target) := by
  induction run generalizing s with
  | refl =>
    subst eq
    exact le_of_eq (by rfl)
  | @matching start mid finish a b c matched next later ih =>
    subst next
    have matching : Match s.tag a b c := by simpa only [eq] using matched
    have bound := matching_heavyPotential hε contents exactBins a b c matching
    have newContents : ContentsInvariant ε (relabel s (matchBins s.tag a b c)) :=
      fun b => (matching.relabels b).contents hε (contents b)
    have newExact := relabel_exact exactBins _ matching.relabels
    have tail := ih (relabel s (matchBins s.tag a b c)) (by simp only [relabel, eq]) newContents newExact
    exact bound.trans (by simpa only [relabel] using tail)
  | @transfer start finish noMatch b member excess later ih =>
    have tag : s.tag b = .quarterOneFive := by simpa only [eq] using member
    have bound := transfer_heavyPotential hε contents exactBins b tag
    have changes := transfer_relabels s.tag b tag
    have newContents : ContentsInvariant ε (relabel s (Function.update s.tag b .complete)) :=
      fun i => (changes i).contents hε (contents i)
    have tail := ih (relabel s (Function.update s.tag b .complete)) (by simp only [relabel, eq])
      newContents (relabel_exact exactBins _ changes)
    exact bound.trans (by simpa only [relabel] using tail)

theorem normalizeState_heavyPotential {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (exactBins : ExactBins s) :
    heavyPotential ε s ≤ heavyPotential ε (normalizeState s) :=
  (normalizeState_run s).heavyPotential_mono hε s rfl contents exactBins

theorem admitQuarter_heavyPotential {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (exactBins : ExactBins s) (b : Fin m) :
    heavyPotential ε s ≤ heavyPotential ε (admitQuarter s b) := by
  unfold admitQuarter
  split_ifs with guard
  · exact transfer_heavyPotential hε contents exactBins b guard.1
  · rfl

theorem swapped_heavyPotential {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (hε : Admissible ε) (data : SwapData ε s a b) :
    heavyPotential ε s ≤ heavyPotential ε (swapped data) := by
  apply Finset.sum_le_sum
  intro i _
  by_cases first : i = a
  · subst i
    have old : heavyContribution ε s a = 0 := by
      simp [heavyContribution, data.firstTag, Tag.heavyComplete, LowSmall, Tag.smallBin]
    have notLow : ¬LowSmall ε (swapped data) a := by
      intro low; exact (swapped_lowSmall data low).1 rfl
    rw [old, heavyContribution_other a (by simp [swapped, data.distinct, Tag.heavyComplete]) notLow]
  by_cases second : i = b
  · subst i
    have source : Swappable ε s b := ⟨data.secondTag, data.big, data.chosen ++ data.rest,
      data.bigSize, data.secondContents, data.zeroWeight⟩
    have old := heavyContribution_source_nonpos b source
    have new := heavyContribution_complete_nonneg (ε := ε) (s := swapped data) b
      (by simp [swapped, Tag.heavyComplete]) (by have bound := swapped_frozen_volume data; linarith [hε.2])
    exact old.trans new
  · exact le_of_eq (heavyContribution_congr i (by simp [swapped, first, second])
      (by simp [swapped, first, second]) (by simp [swapped, first, second]))

theorem finishSwap_heavyPotential {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (a : Fin m) : heavyPotential ε s ≤ heavyPotential ε (finishSwap ε s a) := by
  unfold finishSwap
  split_ifs
  · exact swapped_heavyPotential hε _
  · rfl

theorem postprocess_heavyPotential {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (exactBins : ExactBins s) (choice : Choice m) :
    heavyPotential ε s ≤ heavyPotential ε (postprocess ε s choice) := by
  unfold postprocess
  split_ifs
  · exact normalizeState_heavyPotential hε ready.contents exactBins
  · have admitted := admitQuarter_heavyPotential hε ready.contents exactBins choice.bin
    have newExact : ExactBins (admitQuarter s choice.bin) := by
      unfold admitQuarter
      split_ifs with guard
      · exact relabel_exact exactBins _ (transfer_relabels s.tag choice.bin guard.1)
      · exact exactBins
    have normalized := normalizeState_heavyPotential hε (ready.admitQuarter hε choice.bin).contents newExact
    unfold postprocessNew
    split_ifs
    · exact admitted.trans (normalized.trans (finishSwap_heavyPotential hε choice.bin))
    · exact admitted.trans normalized

end BinStretching.Starting
