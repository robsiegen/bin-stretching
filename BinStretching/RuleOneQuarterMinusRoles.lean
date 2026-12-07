module

public import BinStretching.RuleOneBindingPreservation

/-!
# Quarter-minus outside roles follow the opening choices

Only the current active bin needs a special/outside classification.
Closed special bins are no longer members of the special set, so using
their present membership to classify their historical role would be an
incorrectly restrictive interface.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

def QuarterMinusRoles {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : Prop :=
  ∀ i : Fin (s.layout.methods.ff .quarterMinus).state.opened,
    (s.layout.ffBinding .quarterMinus).address i ∈ s.base.table.active .quarterMinus →
    (s.layout.ffBinding .quarterMinus).address i ∉ s.base.physical.pool.special → i.val % 4 = 3

theorem QuarterMinusRoles.empty {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored)
    (empty : s.base.table.active .quarterMinus = ∅) : QuarterMinusRoles s := by
  intro i hi
  rw [empty] at hi
  simp at hi

theorem FFOpening.quarterMinus_conditions {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : FFOpening initial capacity ignored s .quarterMinus)
    (roles : QuarterMinusRoles s) (i : Fin (a.method.state.opened - FFKind.quarterMinus.keep))
    (active : a.binding.closureAddress i ∈ s.base.table.active .quarterMinus)
    (outside : a.binding.closureAddress i ∉ s.base.physical.pool.special) :
    FFOutsideConditions a.method ⟨i.val, i.isLt.trans_le ((Nat.sub_le _ _).trans a.method.run.shape.1)⟩ := by
  have old : i.val < (s.layout.methods.ff .quarterMinus).state.opened := by
    have hi := i.isLt
    change i.val < (s.layout.methods.ff .quarterMinus).state.opened + 1 - 1 at hi
    omega
  have address : a.binding.closureAddress i = (s.layout.ffBinding .quarterMinus).address ⟨i.val, old⟩ := by
    exact appendAddress_castSucc (s.layout.ffBinding .quarterMinus).address a.bin (a.fresh (.inl .quarterMinus)) ⟨i.val, old⟩
  rw [address] at active outside
  exact roles ⟨i.val, old⟩ active outside

theorem FFOpening.quarterMinus_active {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : FFOpening initial capacity ignored s .quarterMinus) :
    a.binding.active = {a.bin} := by
  have subset : {a.bin} ⊆ a.binding.active := by simpa using a.active_properties.1
  exact (Finset.eq_of_subset_of_card_le subset (by simpa [FFKind.keep] using a.binding.active_card)).symm

theorem FFOpening.quarterMinus_roles {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s : State m ε ignored} (a : FFOpening initial capacity ignored s .quarterMinus)
    (choice : a.bin ∉ s.base.physical.pool.special → a.j.val % 4 = 3)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active .quarterMinus \ a.binding.active)
      (BinPool.touch s.base.physical.pool a.bin) pool) : QuarterMinusRoles (a.state pool) := by
  intro i active outside
  change a.binding.address i ∈ a.binding.active at active
  change a.binding.address i ∉ pool.special at outside
  rw [a.quarterMinus_active, Finset.mem_singleton] at active
  have last : a.binding.address (Fin.last (s.layout.methods.ff .quarterMinus).state.opened) = a.bin :=
    appendAddress_last (s.layout.ffBinding .quarterMinus).address a.bin (a.fresh (.inl .quarterMinus))
  have index := a.binding.address.injective (active.trans last.symm)
  have value : i.val = (s.layout.methods.ff .quarterMinus).state.opened := congrArg Fin.val index
  have notSpecial : a.bin ∉ s.base.physical.pool.special := by
    intro hb
    apply outside
    rw [active, batch.summary.2.1]
    exact Finset.mem_sdiff.mpr ⟨hb, fun hr => (Finset.mem_sdiff.mp hr).2 a.active_properties.1⟩
  change i.val % 4 = 3
  rw [value, ← a.next]
  exact choice notSpecial


theorem QuarterMinusRoles.after_promotions {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} (roles : QuarterMinusRoles s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    {pool : BinPool.State m} (batch : BinPool.PromotionBatch s.requested s.base.physical.pool pool) :
    QuarterMinusRoles (s.promoted pool) := by
  intro i active outside
  have touched : (s.layout.ffBinding .quarterMinus).address i ∈ s.base.physical.pool.touched := by
    have ha : (s.layout.ffBinding .quarterMinus).address i ∈ FillUpStages.activeBins s.base.table.active :=
      Finset.mem_biUnion.mpr ⟨.quarterMinus, Finset.mem_univ _, active⟩
    rw [tracked.half] at ha
    exact (Finset.mem_inter.mp ha).2
  exact roles i active (fun hs => outside ((batch.touched_special _ touched).mpr hs))

theorem QuarterMinusRoles.after_finish_funding {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} (roles : QuarterMinusRoles s) : QuarterMinusRoles s.finishedFunding := roles

end BinStretching.RuleOne.Controller
