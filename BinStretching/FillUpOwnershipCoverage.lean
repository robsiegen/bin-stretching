module

public import BinStretching.FillUpCountingCharges

/-! # Every used initially unused bin is covered by an actual method -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

open scoped BigOperators

theorem Operation.owned_mono {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (op : Operation initial capacity ignored ε s items t) (kind : Family) :
    s.layout.owned kind ⊆ t.layout.owned kind := by
  intro b owned
  cases op with
  | replan other plan => simpa [State.replanned] using owned
  | ffPack a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · cases kind <;> cases other <;> rfl
      · rfl
      · rfl
    exact same ▸ owned
  | mixed a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · cases kind <;> cases other <;> rfl
      · rfl
      · rfl
    exact same ▸ owned
  | hardPack a =>
    rename_i other
    have same : a.state.layout.owned kind = s.layout.owned kind := by
      rcases kind with kind | (kind | kind)
      · rfl
      · cases kind <;> cases other <;> rfl
      · rfl
    exact same ▸ owned
  | ffOpen a role pool batch =>
    rename_i other
    change b ∈ a.layout.owned kind
    simp only [FFOpening.layout, Layout.withFF_owned, Layout.after_steps_owned]
    split_ifs with same
    · subst kind
      have expansion : a.binding.owned = insert a.bin (s.layout.ffBinding other).owned :=
        (s.layout.ffBinding other).after_open_owned a.j a.next a.bin (a.fresh (.inl other)) a.x a.release a.method.run
      rw [expansion]
      exact Finset.mem_insert_of_mem owned
    · exact owned
  | hardStart a =>
    change b ∈ a.layout.owned kind
    simp only [HardStart.layout, Layout.withHard_owned, Layout.after_steps_owned]
    split_ifs with same
    · subst kind; exact Finset.mem_insert_of_mem owned
    · exact owned
  | hardAdvance a pool batch =>
    change b ∈ a.layout.owned kind
    simp only [HardAdvance.layout, Layout.withHard_owned, Layout.after_steps_owned]
    split_ifs with same
    · subst kind; exact Finset.mem_insert_of_mem owned
    · exact owned
  | immediate a pool batch =>
    change b ∈ a.layout.owned kind
    rw [a.owned]
    split_ifs
    · exact Finset.mem_insert_of_mem owned
    · exact owned
  | retained | promote | stageTwo | stageThree | stageFour | finishFunding => exact owned

theorem Operation.packed_owned_or_removed {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (op : Operation initial capacity ignored ε s items t) (b : Fin m) (packed : op.packedBin = some b) :
    (∃ kind, b ∈ t.layout.owned kind) ∨ b ∉ s.base.physical.pool.unused := by
  have mono := op.owned_mono
  cases op with
  | ffPack a =>
    rename_i kind
    have eq : ((s.layout.ffBinding kind).address ⟨a.j.val, a.opened⟩) = b := Option.some.inj packed
    subst b
    exact Or.inl ⟨.inl kind, mono _ (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)⟩
  | mixed a =>
    rename_i kind
    have eq : a.bin = b := Option.some.inj packed
    subst b
    exact Or.inl ⟨.inl kind, mono _ (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)⟩
  | hardPack a =>
    rename_i kind
    have eq : a.current = b := Option.some.inj packed
    subst b
    exact Or.inl ⟨.inr (.inl kind), mono _ a.binding.owned⟩
  | ffOpen a role pool batch =>
    rename_i kind
    have eq : a.bin = b := Option.some.inj packed
    subst b
    left
    refine ⟨.inl kind, ?_⟩
    change a.bin ∈ a.layout.owned (.inl kind)
    simp only [FFOpening.layout, Layout.withFF_owned, ↓reduceIte]
    have expansion : a.binding.owned = insert a.bin (s.layout.ffBinding kind).owned :=
      (s.layout.ffBinding kind).after_open_owned a.j a.next a.bin (a.fresh (.inl kind)) a.x a.release a.method.run
    rw [expansion]
    exact Finset.mem_insert_self _ _
  | hardStart a =>
    rename_i kind
    have eq : a.bin = b := Option.some.inj packed
    subst b
    left
    refine ⟨.inr (.inl kind), ?_⟩
    change a.bin ∈ a.layout.owned (.inr (.inl kind))
    simp [HardStart.layout]
  | hardAdvance a pool batch =>
    rename_i kind
    have eq : a.bin = b := Option.some.inj packed
    subst b
    left
    refine ⟨.inr (.inl kind), ?_⟩
    change a.bin ∈ a.layout.owned (.inr (.inl kind))
    simp [HardAdvance.layout]
  | immediate a pool batch =>
    have eq : a.bin = b := Option.some.inj packed
    subst b
    left
    refine ⟨.inr (.inr ()), ?_⟩
    change a.bin ∈ a.layout.owned (.inr (.inr ()))
    simp [a.owned]
  | retained c x nonneg within fits removed =>
    have eq : c = b := Option.some.inj packed
    exact Or.inr (eq ▸ removed)
  | replan | promote | stageTwo | stageThree | stageFour | finishFunding => cases packed

theorem MethodRun.touched_owned {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (run : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε) :
    ∀ b ∈ unused, b ∈ s.base.physical.pool.touched → ∃ kind, b ∈ s.layout.owned kind := by
  induction run with
  | initial layout empty => simp [FillUpExecution.initial, PhysicalPool.initial, BinPool.initial]
  | next previous op ih =>
    intro b initial touched
    rcases (op.touched_exact b).mp touched with old | packed
    · obtain ⟨kind, owned⟩ := ih b initial old
      exact ⟨kind, op.owned_mono kind owned⟩
    · rcases op.packed_owned_or_removed b packed with owned | removed
      · exact owned
      · obtain ⟨kind, owned⟩ := ih b initial (by
          by_contra untouched
          exact removed ((previous.invariants hε).1.invariants.1.from_initial.pool_steps.untouched_unused b initial untouched))
        exact ⟨kind, op.owned_mono kind owned⟩

theorem MethodRun.coverage_bound {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (run : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε)
    (target : Finset (Fin m)) (initial : target ⊆ unused) (covered : target ⊆ s.base.physical.pool.touched) :
    target.card ≤ ∑ kind, (target ∩ s.layout.owned kind).card := by
  classical
  have subset : target ⊆ Finset.univ.biUnion (fun kind => target ∩ s.layout.owned kind) := by
    intro b member
    obtain ⟨kind, owned⟩ := run.touched_owned hε b (initial member) (covered member)
    exact Finset.mem_biUnion.mpr ⟨kind, Finset.mem_univ _, Finset.mem_inter.mpr ⟨member, owned⟩⟩
  exact (Finset.card_le_card subset).trans (Finset.card_biUnion_le)

end BinStretching.RuleOne.Controller

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
open scoped BigOperators

theorem Result.exhausted_coverage {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (exhausted : Exhausted classes result.final.prepared.state) :
    classes.empty.card ≤ ∑ kind, (classes.empty ∩ result.final.prepared.state.layout.owned kind).card :=
  result.final.prepared.run.toMethodRun.coverage_bound result.assumptions.admissible
    classes.empty result.assumptions.emptyInitial exhausted

end BinStretching.FillUpPolicy
