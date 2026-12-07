module

public import BinStretching.RuleOneOpening

/-! # The last one or two First Fit bins form the actual active set -/

@[expose] public section

namespace BinStretching.RuleOne

section

variable {m n keep : ℕ} {capacity upper released : Fin n → ℝ}
  {s : OrderedFirstFit.State n} {run : OrderedFirstFit.Run keep capacity upper s}
  {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}

def FFBinding.active (binding : FFBinding run released ignored physical) : Finset (Fin m) :=
  binding.owned \ Finset.univ.map binding.closureAddress

theorem FFBinding.closed_subset_owned (binding : FFBinding run released ignored physical) :
    Finset.univ.map binding.closureAddress ⊆ binding.owned := by
  intro b hb
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
  exact Finset.mem_map.mpr ⟨⟨i.val, i.isLt.trans_le (Nat.sub_le _ _)⟩, Finset.mem_univ _, rfl⟩

theorem FFBinding.active_card (binding : FFBinding run released ignored physical) : binding.active.card ≤ keep := by
  rw [FFBinding.active, Finset.card_sdiff_of_subset binding.closed_subset_owned]
  simp only [FFBinding.owned, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

theorem FFBinding.after_open_owned (binding : FFBinding run released ignored physical)
    (j : Fin n) (next : j.val = s.opened) (b : Fin m) (fresh : b ∉ binding.owned) (x : ℝ)
    (release : released j ≤ ignored b)
    (nextRun : OrderedFirstFit.Run keep capacity upper (OrderedFirstFit.put s j x (s.opened + 1))) :
    (binding.after_open j next b fresh x release nextRun).owned = insert b binding.owned :=
  appendAddress_image binding.address b fresh

theorem FFBinding.after_open_closed (binding : FFBinding run released ignored physical)
    (j : Fin n) (next : j.val = s.opened) (b : Fin m) (fresh : b ∉ binding.owned) (x : ℝ)
    (release : released j ≤ ignored b)
    (nextRun : OrderedFirstFit.Run keep capacity upper (OrderedFirstFit.put s j x (s.opened + 1))) :
    Finset.univ.map binding.closureAddress ⊆
      Finset.univ.map (binding.after_open j next b fresh x release nextRun).closureAddress := by
  intro c hc
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hc
  have hi : i.val < s.opened + 1 - keep := by have := i.isLt; omega
  refine Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
  change appendAddress binding.address b fresh ⟨i.val, _⟩ = binding.address ⟨i.val, _⟩
  exact appendAddress_castSucc binding.address b fresh ⟨i.val, i.isLt.trans_le (Nat.sub_le _ _)⟩

theorem FFBinding.after_open_new_not_closed (binding : FFBinding run released ignored physical)
    (j : Fin n) (next : j.val = s.opened) (b : Fin m) (fresh : b ∉ binding.owned) (x : ℝ)
    (release : released j ≤ ignored b)
    (nextRun : OrderedFirstFit.Run keep capacity upper (OrderedFirstFit.put s j x (s.opened + 1)))
    (hk : 0 < keep) :
    b ∉ Finset.univ.map (binding.after_open j next b fresh x release nextRun).closureAddress := by
  intro hb
  obtain ⟨i, _, he⟩ := Finset.mem_map.mp hb
  have hi : i.val < s.opened := by have := i.isLt; dsimp [OrderedFirstFit.put] at this; omega
  apply fresh
  refine Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
  change appendAddress binding.address b fresh ⟨i.val, _⟩ = b at he
  have ha := appendAddress_castSucc binding.address b fresh ⟨i.val, hi⟩
  exact ha.symm.trans he

theorem FFBinding.after_open_active (binding : FFBinding run released ignored physical)
    (j : Fin n) (next : j.val = s.opened) (b : Fin m) (fresh : b ∉ binding.owned) (x : ℝ)
    (release : released j ≤ ignored b)
    (nextRun : OrderedFirstFit.Run keep capacity upper (OrderedFirstFit.put s j x (s.opened + 1)))
    (hk : 0 < keep) :
    b ∈ (binding.after_open j next b fresh x release nextRun).active ∧
      (binding.after_open j next b fresh x release nextRun).active ⊆ insert b binding.active ∧
      binding.active \ (binding.after_open j next b fresh x release nextRun).active ⊆
        Finset.univ.map (binding.after_open j next b fresh x release nextRun).closureAddress := by
  have owned := binding.after_open_owned j next b fresh x release nextRun
  have closed := binding.after_open_closed j next b fresh x release nextRun
  refine ⟨Finset.mem_sdiff.mpr ⟨?_, binding.after_open_new_not_closed j next b fresh x release nextRun hk⟩, ?_, ?_⟩
  · rw [owned]
    exact Finset.mem_insert_self _ _
  · intro c hc
    have hm := Finset.mem_sdiff.mp hc
    rw [owned] at hm
    rcases Finset.mem_insert.mp hm.1 with rfl | old
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨old, fun h => hm.2 (closed h)⟩)
  · intro c hc
    have old := (Finset.mem_sdiff.mp hc).1
    have notNew := (Finset.mem_sdiff.mp hc).2
    have ho : c ∈ (binding.after_open j next b fresh x release nextRun).owned := by
      rw [owned]
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp old).1
    by_contra hn
    exact notNew (Finset.mem_sdiff.mpr ⟨ho, hn⟩)

end
end BinStretching.RuleOne
