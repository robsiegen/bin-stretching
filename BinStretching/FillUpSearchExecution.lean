module

public import BinStretching.FillUpGeometry
public import BinStretching.FillUpStageExecution

/-! # Physical execution of the ordered fitting-bin searches -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem removedSearch_spec {m : ℕ} (initial capacity : Fin m → ℝ)
    (physical : PhysicalPool.State m) (firstUse : List (Fin m)) (x : ℝ) (b : Fin m)
    (found : removedSearch initial capacity physical firstUse x = some b) :
    b ∉ physical.pool.unused ∧ fits initial capacity physical.packing x b ∧
      ∃ i : Fin firstUse.length, firstUse.get i = b ∧
        ∀ j, j < i → firstUse.get j ∉ physical.pool.unused →
          ¬ fits initial capacity physical.packing x (firstUse.get j) := by
  classical
  unfold removedSearch at found
  cases he : first ((Finset.univ : Finset (Fin firstUse.length)).filter fun i =>
      firstUse.get i ∉ physical.pool.unused ∧ fits initial capacity physical.packing x (firstUse.get i)) with
  | none => rw [he] at found; cases found
  | some i =>
    rw [he] at found
    have eq : firstUse.get i = b := Option.some.inj found
    obtain ⟨member, least⟩ := (first_spec _ _).mp he
    obtain ⟨removed, fit⟩ := (Finset.mem_filter.mp member).2
    refine ⟨eq ▸ removed, eq ▸ fit, i, eq, ?_⟩
    intro j hj removedJ fitJ
    exact (not_le_of_gt hj) (least j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, removedJ, fitJ⟩))


section

variable {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}



end
end BinStretching.FillUpPolicy
