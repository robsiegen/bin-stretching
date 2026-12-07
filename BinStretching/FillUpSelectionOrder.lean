module

public import BinStretching.FillUpGeometry

/-! # The selection invariant needed by online First Fit profiles -/

@[expose] public section

namespace BinStretching.RuleOne.Controller

theorem Operation.pool_steps {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t) :
    BinPool.Steps s.base.physical.pool t.base.physical.pool := by
  cases operation with
  | replan => exact .refl _
  | ffPack a => exact .next (.refl _) (.touch _ _)
  | ffOpen a choice pool batch => exact (BinPool.Steps.next (.refl _) (.touch _ _)).trans batch.steps
  | mixed a => exact .next (.refl _) (.touch _ _)
  | retained b x nonneg within fits removed => exact .next (.refl _) (.touch _ _)
  | hardPack a => exact .next (.refl _) (.touch _ _)
  | hardStart a => exact .next (.refl _) (.touch _ _)
  | hardAdvance a pool batch => exact (BinPool.Steps.next (.refl _) (.touch _ _)).trans batch.steps
  | immediate a pool batch => exact (BinPool.Steps.next (.refl _) (.touch _ _)).trans batch.steps
  | promote pool batch => exact (batch.physical_steps _ initial capacity).pool_steps
  | stageTwo stage pool batch => exact batch.steps
  | stageThree stage pool batch => exact batch.steps
  | stageFour => exact .refl _
  | finishFunding => exact .refl _

theorem Operation.fresh_subset {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t) :
    FillUpPolicy.fresh t.base.physical.pool ⊆ FillUpPolicy.fresh s.base.physical.pool := by
  intro b hb
  obtain ⟨unused, untouched⟩ := Finset.mem_sdiff.mp hb
  exact Finset.mem_sdiff.mpr ⟨operation.pool_steps.unused_subset unused,
    fun ht => untouched (operation.pool_steps.touched_mono ht)⟩

def OrderedFF {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (s : State m ε ignored) : Prop :=
  ∀ kind : FFKind, kind = .firstSmall ∨ kind = .quarter →
    ∀ a ∈ s.layout.owned (.inl kind), ∀ b ∈ FillUpPolicy.fresh s.base.physical.pool, a < b

def Operation.LeftmostChoices {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t) : Prop :=
  match operation with
  | .ffOpen (kind := kind) a _ _ _ => kind = .firstSmall ∨ kind = .quarter →
      ∀ b ∈ FillUpPolicy.fresh s.base.physical.pool, a.bin ≤ b
  | _ => True

theorem Operation.preserves_order {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (before : OrderedFF s) (choice : operation.LeftmostChoices) : OrderedFF t := by
  intro kind tracked b owned c fresh
  have oldFresh := operation.fresh_subset fresh
  cases operation with
  | replan other plan =>
    have oldOwned : b ∈ s.layout.owned (.inl kind) := by simpa [State.replanned] using owned
    exact before kind tracked b oldOwned c oldFresh
  | ffPack a =>
    rename_i other
    cases kind <;> cases other <;> exact before _ tracked b owned c oldFresh
  | ffOpen a role pool batch =>
    rename_i other
    by_cases same : kind = other
    · subst kind
      have member : b ∈ a.binding.owned := by
        change b ∈ a.layout.owned (.inl other) at owned
        simpa [FFOpening.layout] using owned
      have expansion : a.binding.owned = insert a.bin (s.layout.ffBinding other).owned :=
        (s.layout.ffBinding other).after_open_owned a.j a.next a.bin (a.fresh (.inl other)) a.x a.release a.method.run
      rw [expansion] at member
      rcases Finset.mem_insert.mp member with rfl | old
      · have le := choice tracked c oldFresh
        have ne : a.bin ≠ c := by
          intro eq
          have untouched := (Finset.mem_sdiff.mp fresh).2
          change c ∉ pool.touched at untouched
          rw [batch.summary.2.2] at untouched
          exact untouched (eq ▸ Finset.mem_insert_self _ _)
        exact lt_of_le_of_ne le ne
      · exact before other tracked b old c oldFresh
    · have oldOwned : b ∈ s.layout.owned (.inl kind) := by
        change b ∈ a.layout.owned (.inl kind) at owned
        simpa [FFOpening.layout, same] using owned
      exact before kind tracked b oldOwned c oldFresh
  | mixed a =>
    rename_i other
    cases kind <;> cases other <;> exact before _ tracked b owned c oldFresh
  | retained => exact before kind tracked b owned c oldFresh
  | hardPack => exact before kind tracked b owned c oldFresh
  | hardStart => exact before kind tracked b owned c oldFresh
  | hardAdvance => exact before kind tracked b owned c oldFresh
  | immediate => exact before kind tracked b owned c oldFresh
  | promote => exact before kind tracked b owned c oldFresh
  | stageTwo => exact before kind tracked b owned c oldFresh
  | stageThree => exact before kind tracked b owned c oldFresh
  | stageFour => exact before kind tracked b owned c oldFresh
  | finishFunding => exact before kind tracked b owned c oldFresh

def FFOrigin {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} (unused : Finset (Fin m))
    (s : State m ε ignored) : Prop := ∀ kind : FFKind, s.layout.owned (.inl kind) ⊆ unused

theorem Operation.preserves_ff_origin {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused : Finset (Fin m)} {s t : State m ε ignored} {items : List ℝ}
    (operation : Operation initial capacity ignored ε s items t)
    (before : FFOrigin unused s) (subset : s.base.physical.pool.unused ⊆ unused) : FFOrigin unused t := by
  intro kind b owned
  cases operation with
  | replan other plan => exact before kind (by simpa [State.replanned] using owned)
  | ffPack a => rename_i other; cases kind <;> cases other <;> exact before _ owned
  | mixed a => rename_i other; cases kind <;> cases other <;> exact before _ owned
  | ffOpen a role pool batch =>
    rename_i other
    by_cases same : kind = other
    · subst kind
      have member : b ∈ a.binding.owned := by
        change b ∈ a.layout.owned (.inl other) at owned
        simpa [FFOpening.layout] using owned
      have expansion : a.binding.owned = insert a.bin (s.layout.ffBinding other).owned :=
        (s.layout.ffBinding other).after_open_owned a.j a.next a.bin (a.fresh (.inl other)) a.x a.release a.method.run
      rw [expansion] at member
      rcases Finset.mem_insert.mp member with rfl | old
      · exact subset a.unused
      · exact before other old
    · apply before kind
      change b ∈ a.layout.owned (.inl kind) at owned
      simpa [FFOpening.layout, same] using owned
  | retained | hardPack | hardStart | hardAdvance | immediate | promote | stageTwo | stageThree | stageFour | finishFunding =>
    exact before kind owned

theorem MethodRun.ff_origin {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε) :
    FFOrigin unused s := by
  induction h with
  | initial layout empty => intro kind; change layout.owned (.inl kind) ⊆ unused; simp [empty]
  | next previous operation ih =>
    exact operation.preserves_ff_origin ih (previous.invariants hε).1.invariants.1.from_initial.pool_steps.unused_subset

theorem PhysicalMethodRun.selected_capacity_order {m : ℕ} {ε initialΦ : ℝ} {initial ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : PhysicalMethodRun initial (fun _ => 18 - 2 * ε) ignored initialΦ ε unused special sources xs s)
    (hε : Admissible ε) (classes : FillUpPolicy.Classes m)
    (geometry : FillUpPolicy.Geometry ε initial ignored unused classes) (ordered : OrderedFF s)
    (kind : FFKind) (tracked : kind = .firstSmall ∨ kind = .quarter)
    (observed : kind.observed s.base.table.stage) (b : Fin m)
    (fresh : b ∈ FillUpPolicy.fresh s.base.physical.pool) :
    ∀ i : Fin (s.layout.methods.ff kind).n, i.val < (s.layout.methods.ff kind).state.opened →
      min ((s.layout.methods.ff kind).capacity i) (12 + 4 * ε) ≤
        min (18 - 2 * ε - initial b) (12 + 4 * ε) := by
  intro i opened
  let j : Fin (s.layout.methods.ff kind).state.opened := ⟨i.val, opened⟩
  have owned : (s.layout.ffBinding kind).address j ∈ s.layout.owned (.inl kind) :=
    Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have left := ordered kind tracked _ owned b fresh
  have origin := h.toMethodRun.ff_origin hε kind owned
  have unusedNow := (Finset.mem_sdiff.mp fresh).1
  have originB := (h.invariants hε).1.invariants.1.from_initial.pool_steps.unused_subset unusedNow
  have cap := (h.exact_bindings hε kind observed).2 j
  change 18 - 2 * ε - initial ((s.layout.ffBinding kind).address j) = (s.layout.methods.ff kind).capacity i at cap
  rw [← cap]
  exact geometry.capped_capacity_order _ b origin originB left.le

end BinStretching.RuleOne.Controller
