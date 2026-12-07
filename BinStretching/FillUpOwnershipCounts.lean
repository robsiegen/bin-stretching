module

public import BinStretching.FillUpComplete

/-! # Disjoint method bins are drawn from the actual initial unused set -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open scoped BigOperators

def OwnershipOrigin {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (unused : Finset (Fin m))
    (s : State m ε ignored) : Prop := ∀ kind : Family, s.layout.owned kind ⊆ unused

theorem Operation.preserves_ownership_origin {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused : Finset (Fin m)} {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (before : OwnershipOrigin unused s) (subset : s.base.physical.pool.unused ⊆ unused) :
    OwnershipOrigin unused t := by
  intro kind b owned
  cases operation with
  | replan other plan => exact before kind (by simpa [State.replanned] using owned)
  | ffPack a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · cases kind <;> cases other <;> rfl
      · rfl
      · rfl
    exact before kind (same ▸ owned)
  | mixed a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · cases kind <;> cases other <;> rfl
      · rfl
      · rfl
    exact before kind (same ▸ owned)
  | hardPack a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · rfl
      · cases kind <;> cases other <;> rfl
      · rfl
    exact before kind (same ▸ owned)
  | ffOpen a role pool batch =>
    rename_i other
    change b ∈ a.layout.owned kind at owned
    simp only [FFOpening.layout, Layout.withFF_owned, Layout.after_steps_owned] at owned
    split_ifs at owned with same
    · subst kind
      have expansion : a.binding.owned = insert a.bin (s.layout.ffBinding other).owned :=
        (s.layout.ffBinding other).after_open_owned a.j a.next a.bin (a.fresh (.inl other)) a.x a.release a.method.run
      rw [expansion] at owned
      rcases Finset.mem_insert.mp owned with rfl | old
      · exact subset a.unused
      · exact before (.inl other) old
    · exact before kind owned
  | hardStart a =>
    rename_i other
    change b ∈ a.layout.owned kind at owned
    simp only [HardStart.layout, Layout.withHard_owned, Layout.after_steps_owned] at owned
    split_ifs at owned
    · rcases Finset.mem_insert.mp owned with rfl | old
      · exact subset a.unused
      · exact before (.inr (.inl other)) old
    · exact before kind owned
  | hardAdvance a pool batch =>
    rename_i other
    change b ∈ a.layout.owned kind at owned
    simp only [HardAdvance.layout, Layout.withHard_owned, Layout.after_steps_owned] at owned
    split_ifs at owned
    · rcases Finset.mem_insert.mp owned with rfl | old
      · exact subset a.unused
      · exact before (.inr (.inl other)) old
    · exact before kind owned
  | immediate a pool batch =>
    change b ∈ a.layout.owned kind at owned
    rw [a.owned] at owned
    split_ifs at owned
    · rcases Finset.mem_insert.mp owned with rfl | old
      · exact subset a.unused
      · exact before kind old
    · exact before kind owned
  | retained | promote | stageTwo | stageThree | stageFour | finishFunding => exact before kind owned

theorem MethodRun.ownership_origin {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (run : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε) :
    OwnershipOrigin unused s := by
  induction run with
  | initial layout empty => intro kind; change layout.owned kind ⊆ unused; simp [empty]
  | next previous operation ih =>
    exact operation.preserves_ownership_origin ih
      (previous.invariants hε).1.invariants.1.from_initial.pool_steps.unused_subset

theorem MethodRun.owned_bin_budget {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (run : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε) :
    (∑ k, (s.layout.owned k).card) ≤ unused.card := by
  classical
  have separate := (run.invariants hε).1.invariants.1.valid.1
  rw [← Finset.card_biUnion (fun i _ j _ different => separate different)]
  apply Finset.card_le_card
  intro b member
  obtain ⟨kind, _, owned⟩ := Finset.mem_biUnion.mp member
  exact run.ownership_origin hε kind owned


end BinStretching.RuleOne.Controller
