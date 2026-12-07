module

public import BinStretching.StartingNiceHistory

/-! # A late dominant opening excludes nice bins throughout the remaining prefix -/

@[expose] public section

namespace BinStretching.Starting

theorem Result.dominant_no_niceOne_final {m : ℕ} {ε : ℝ} {past arrivals : List ℝ} {t : State m}
    (before : Result m ε past) (hε : Admissible ε) (dense : DenseComplete ε before.final)
    (execution : FirstFitAvoidingTrace ε before.final arrivals t) (nonneg : ∀ x ∈ arrivals, 0 ≤ x)
    (bounded : ∀ x ∈ arrivals, x ≤ 12) (noSix : ∀ i, ((t.virtual i).map (bigWeight ε)).sum < 6)
    (b : Fin m) (new : before.final.tag b = .empty) (opening : DominantOpening ε before.final arrivals b) :
    tagCount t.tag .niceOne = 0 := by
  obtain ⟨front, x, rest, mid, choice, inputSplit, prefixRun, found, selected, emptyBin, size⟩ := opening
  have allNonneg : ∀ y ∈ front ++ x :: rest, 0 ≤ y := by simpa only [inputSplit] using nonneg
  have upper : x ≤ 12 := bounded x (by rw [inputSplit]; simp)
  rw [inputSplit] at execution
  obtain ⟨middle, first, suffix⟩ := execution.split front (x :: rest)
  have same : middle = mid := Option.some.inj (first.trace.run.symm.trans prefixRun)
  subst middle
  have midNoSix := run_no_six_before hε suffix.trace.run noSix
  cases suffix with
  | @cons _ next _ _ _ notFirstFit step later =>
    have prefixNonneg : ∀ y ∈ before.consumed ++ front, 0 ≤ y := by
      intro y member
      rcases List.mem_append.mp member with old | recent
      · exact before.consumed_nonneg y old
      · exact allNonneg y (List.mem_append_left _ recent)
    let current := (before.trace.append first.trace).prefixResult hε prefixNonneg
    have selectedEmpty : current.final.tag choice.bin = .empty := by
      change mid.tag choice.bin = .empty
      rw [selected]
      exact emptyBin
    have noOne := (current.dominant_opening_no_nice hε size upper choice found selectedEmpty midNoSix).1
    have notNice : classify ε x ≠ .nice := by
      rcases classify_dominant hε size with kind | kind <;> simp [kind]
    have nextNoOne := advance_no_niceOne noOne notNice step
    have singleton := current.dominant_opening_singleton hε size choice found selectedEmpty next step
    rw [selected] at singleton
    let after := current.afterPrescribed hε (allNonneg x (by simp)) next step
    have nextRun : run ε before.final (front ++ [x]) = some next := by
      rw [run_append, prefixRun]
      simp only [Option.bind_some, run, step]
    have restNonneg : ∀ y ∈ rest, 0 ≤ y := fun y member => allNonneg y (by simp [member])
    have light : next.assigned b ≤ 12 := by rw [singleton.2.2.2]; exact upper
    have noNice := later.no_nice_after_late_complete before hε dense after.trace after.consumed_nonneg nextRun
      restNonneg noSix b new singleton.1 light
    exact run_no_niceOne nextNoOne noNice later.trace.run

theorem Result.no_nice_of_noOne_noSix {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) (one : tagCount result.final.tag .niceOne = 0)
    (noSix : ∀ b, ((result.final.virtual b).map (bigWeight ε)).sum < 6) :
    tagCount result.final.tag .niceTwo = 0 ∧ tagCount result.final.tag .niceThree = 0 := by
  constructor
  · rcases result.nice_weight_support hε with positive | ⟨b, six⟩ | zero
    · omega
    · exact False.elim (not_le_of_gt (noSix b) six)
    · exact zero
  · apply (tagCount_zero_iff _ _).mpr
    intro b triple
    have bound := (result.history.state.ready.contents b).big_units hε
    rw [triple] at bound
    change 6 ≤ ((result.final.virtual b).map (bigWeight ε)).sum at bound
    exact not_le_of_gt (noSix b) bound

end BinStretching.Starting
