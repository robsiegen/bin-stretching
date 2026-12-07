module

public import BinStretching.FillUpCountingCharges

/-! # Exact quota records give the bin and weight coefficients -/

@[expose] public section

namespace BinStretching.RuleOne

theorem HardMethod.largeMinus_counts {ε : ℝ} (a : HardMethod ε .largeMinus) :
    2 * a.state.schedule.outside ≤ a.removed ∧ 3 * a.state.schedule.outside ≤ a.items.length := by
  have discrepancy := a.run.schedule.discrepancy (show 1 ≤ HardKind.largeMinus.ratio ε a.β by norm_num [HardKind.ratio])
  simp only [HardKind.ratio, one_mul] at discrepancy
  have integer : a.state.schedule.outside < a.state.schedule.special + 1 := by
    have bound : (a.state.schedule.outside : ℝ) < (a.state.schedule.special : ℝ) + 1 := by linarith [discrepancy.1]
    exact_mod_cast bound
  have count := a.run.item_count
  simp only [HardKind.quota, largeQuota, one_mul] at count
  simp only [HardMethod.removed]
  omega

theorem HardMethod.quarterPlus_bins {ε : ℝ} (a : HardMethod ε .quarterPlus) :
    5 * a.state.schedule.outside ≤ a.removed + 3 := by
  have discrepancy := a.run.schedule.discrepancy (show 1 ≤ HardKind.quarterPlus.ratio ε a.β by norm_num [HardKind.ratio])
  simp only [HardKind.ratio] at discrepancy
  have integer : 4 * a.state.schedule.outside < a.state.schedule.special + 4 := by
    have bound : 4 * (a.state.schedule.outside : ℝ) < (a.state.schedule.special : ℝ) + 4 := by linarith [discrepancy.1]
    exact_mod_cast bound
  simp only [HardMethod.removed]
  omega

theorem HardMethod.large_quota_counts {ε : ℝ} {kind : HardKind} (a : HardMethod ε kind)
    (large : kind ≠ .quarterPlus) (ratio : 1 ≤ kind.ratio ε a.β) :
    (kind.ratio ε a.β + 1) * (a.state.schedule.outside : ℝ) ≤ a.removed + kind.ratio ε a.β ∧
    (kind.ratio ε a.β + 2) * (a.state.schedule.outside : ℝ) ≤ a.items.length + kind.ratio ε a.β := by
  have discrepancy := a.run.schedule.discrepancy ratio
  have count := a.run.item_count
  have quota : kind.quota = largeQuota := by cases kind <;> simp_all [HardKind.quota]
  rw [quota] at count
  simp only [largeQuota, one_mul] at count
  have counted : (a.items.length : ℝ) = (a.state.schedule.special : ℝ) +
      2 * (a.state.schedule.outside : ℝ) + a.state.active.length := by exact_mod_cast count
  have removed : (a.removed : ℝ) = (a.state.schedule.special : ℝ) + a.state.schedule.outside := by
    simp [HardMethod.removed]
  have active : (0 : ℝ) ≤ a.state.active.length := Nat.cast_nonneg _
  constructor <;> nlinarith [discrepancy.1]

end BinStretching.RuleOne
