module

public import BinStretching.StartingHeavyRouting

/-! # Prescribed insertions preserve the historical heavy-bin lower bound -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem dispatch_nonreset_heavyPotential {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (history : HistoryInvariant ε xs s) (hε : Admissible ε) (exactBins : ExactBins s)
    (smallVolume : SmallVolumeInvariant ε s) (nonneg : 0 ≤ x) (choice : Choice m)
    (found : dispatch ε s x = some choice) (noReset : choice.rule.resetsVolume = false)
    (low : 0 < count s.tag Tag.lowStart) :
    heavyPotential ε s ≤ heavyPotential ε (put s choice.bin x choice.target) := by
  have ready := history.state.ready
  apply Finset.sum_le_sum
  intro b _
  by_cases selected : b = choice.bin
  · subst b
    by_cases oldComplete : s.tag choice.bin = .complete
    · have newComplete := (dispatch_heavy_routing choice found).1 oldComplete
      apply heavyContribution_complete_mono choice.bin (by simp [oldComplete, Tag.heavyComplete])
        (by simp [put, newComplete, Tag.heavyComplete])
      · simpa only [put, Function.update_self] using le_add_of_nonneg_right nonneg
      · exact put_existing_complete_swappable_origin hε ready.contents _ _ _ oldComplete
    have oldTag : (s.tag choice.bin).heavyComplete = false := by
      have active := (dispatch_safe ε s x choice found).1
      cases tag : s.tag choice.bin <;> simp_all [Tag.heavyComplete]
    by_cases oldLow : LowSmall ε s choice.bin
    · rw [heavyContribution_not_complete _ oldTag, ite_eq_left oldLow]
      apply heavyContribution_lower hε
      simpa only [put, Function.update_self] using add_nonneg (ready.account.1 choice.bin) nonneg
    · rw [heavyContribution_other _ oldTag oldLow]
      by_cases completed : choice.target = .complete
      · apply heavyContribution_complete_nonneg choice.bin (by simp [put, completed, Tag.heavyComplete])
        simpa only [put, Function.update_self] using dispatch_new_complete_volume ready hε history.used history.bare
          exactBins smallVolume choice found completed oldComplete low oldLow
      · have target : choice.target.heavyComplete = false := by
          have notFrozen := dispatch_not_frozen found
          cases tag : choice.target <;> simp_all [Tag.heavyComplete]
        have notLow : ¬LowSmall ε (put s choice.bin x choice.target) choice.bin := by
          intro after
          exact oldLow (dispatch_nonreset_lowSmall_origin nonneg choice found noReset _ after)
        rw [heavyContribution_other _ (by simpa only [put, Function.update_self] using target) notLow]
  · exact le_of_eq (heavyContribution_congr b (by simp [put, selected])
      (by simp [put, selected]) (by simp [put, selected]))

theorem HistoryInvariant.placed_small_bound {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (history : HistoryInvariant ε xs s) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    (Finset.univ.filter (LowSmall ε (put s choice.bin x choice.target))).card ≤ 2 := by
  have ready := history.state.ready
  have content := dispatch_contents hε nonneg ready.contents choice found
  have nonempty : choice.target ≠ .empty := by
    intro empty
    rw [empty] at content
    change x :: s.virtual choice.bin = [] at content
    contradiction
  exact lowSmall_card_le_two (ready.dispatched hε nonneg choice found) hε
    (put_used history.used _ _ _ nonempty)
    (dispatch_smallRejection ready hε history.used history.bare history.state.middle
      history.smallRejection nonneg choice found)

theorem dispatch_heavyVolume {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (history : HistoryInvariant ε xs s) (hε : Admissible ε) (exactBins : ExactBins s)
    (smallVolume : SmallVolumeInvariant ε s) (frozen : FrozenInvariant ε s)
    (before : HeavyVolumeInvariant ε s) (nonneg : 0 ≤ x) (choice : Choice m)
    (found : dispatch ε s x = some choice) : HeavyVolumeInvariant ε (put s choice.bin x choice.target) := by
  intro low
  by_cases reset : choice.rule.resetsVolume = true
  · apply heavyPotential_reset hε _ (history.placed_small_bound hε nonneg choice found)
    intro b complete
    have different : b ≠ choice.bin := by
      intro eq; subst b
      have target := ((dispatch_heavy_routing choice found).2.1 reset).2
      simp [put, target] at complete
    simp only [put, Function.update_of_ne different] at complete ⊢
    exact dispatch_reset_heavy hε frozen choice found reset b complete
  · have noReset : choice.rule.resetsVolume = false := Bool.eq_false_iff.mpr reset
    have target := ((dispatch_heavy_routing choice found).2.2 noReset).1
    have counts := count_update s.tag Tag.lowStart choice.bin choice.target
    simp only [target, Bool.false_eq_true, ite_false, Nat.add_zero] at counts
    have oldLow : 0 < count s.tag Tag.lowStart := by
      change 0 < count (Function.update s.tag choice.bin choice.target) Tag.lowStart at low
      omega
    exact (before oldLow).trans (dispatch_nonreset_heavyPotential history hε exactBins smallVolume
      nonneg choice found noReset oldLow)

end BinStretching.Starting
