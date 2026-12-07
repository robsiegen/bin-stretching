module

public import BinStretching.FillUpHardInvariant

/-! # Maintaining quota capacity records while inserting and opening bins -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem live_table_ne {stage : FillUpStages.Stage} {a b : HardKind}
    (ha : hardLive stage a) (hb : hardLive stage b) (ne : a ≠ b) : a.tableKind ≠ b.tableKind := by
  cases stage <;> cases a <;> cases b <;>
    simp_all [hardLive, dormant, retired, HardKind.tableKind]

theorem HardRecord.transport {m : ℕ} {ε β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {kind : HardKind} (old : HardRecord initial capacity β₀ s kind)
    (stage : t.base.table.stage = s.base.table.stage)
    (method : t.layout.methods.hard kind = s.layout.methods.hard kind)
    (active : hardLive s.base.table.stage kind → t.base.table.active kind.tableKind = s.base.table.active kind.tableKind)
    (bindings : hardLive s.base.table.stage kind → ∀ b, HardCurrent s kind b → HardCurrent t kind b) :
    HardRecord initial capacity β₀ t kind := by
  rcases old with done | waiting | ⟨live, empty | ⟨b, binding, bounds, location⟩⟩
  · exact Or.inl (stage ▸ done)
  · refine Or.inr (Or.inl ⟨stage ▸ waiting.1, ?_⟩)
    simpa only [HardEmpty, method] using waiting.2
  · refine Or.inr (Or.inr ⟨stage ▸ live, Or.inl ⟨?_, ?_⟩⟩)
    · simpa only [HardEmpty, method] using empty.1
    · exact (active live).trans empty.2
  · refine Or.inr (Or.inr ⟨stage ▸ live, Or.inr ⟨b, bindings live b binding, ?_, ?_⟩⟩)
    · simpa only [HardBounds, method] using bounds
    · simpa only [HardLocation, stage, method] using location

section

variable {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}

theorem HardReady.after_pack (before : HardReady initial capacity β₀ s)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    {kind : HardKind} (a : HardPacking initial capacity ignored s kind)
    (live : hardLive s.base.table.stage kind) : HardReady initial capacity β₀ a.state := by
  intro k
  have metadata : (a.state.layout.methods.hard k).β = (s.layout.methods.hard k).β := by
    cases kind <;> cases k <;> rfl
  refine ⟨metadata.trans (before k).1, ?_⟩
  by_cases same : k = kind
  · subst k
    rcases (before kind).2 with done | waiting | ⟨_, empty | ⟨b, binding, bounds, location⟩⟩
    · exact False.elim (live.2 done)
    · exact False.elim (live.1 waiting.1)
    · have impossible := a.binding.active.symm.trans empty.2
      simp at impossible
    · have equal : b = a.current := by
        have he := binding.active.symm.trans a.binding.active
        simpa using he
      subst b
      refine Or.inr (Or.inr ⟨live, Or.inr ⟨a.current, a.maintains_current, ?_, ?_⟩⟩)
      · intro x member
        have method : a.state.layout.methods.hard kind = a.method := by cases kind <;> rfl
        rw [method] at member ⊢
        have hx := a.sizes x member
        have hq : (0 : ℝ) ≤ (kind.quota (s.layout.methods.hard kind).state.schedule.phase : ℝ) := Nat.cast_nonneg _
        have product := mul_le_mul_of_nonneg_left hx hq
        exact le_trans product (by linarith [a.capacityQuota])
      · cases kind <;> exact location
  · have method : a.state.layout.methods.hard k = s.layout.methods.hard k := by
      cases kind <;> cases k <;> first | exact False.elim (same rfl) | rfl
    exact (before k).2.transport rfl method (fun _ => rfl)
      (fun _ _ binding => binding.after_other_hardPacking h same a)

theorem HardReady.after_start (before : HardReady initial capacity β₀ s)
    {kind : HardKind} (a : HardStart initial capacity ignored s kind)
    (live : hardLive s.base.table.stage kind)
    (bound : (kind.quota .special : ℝ) * a.x ≤ capacity a.bin - initial a.bin) :
    HardReady initial capacity β₀ a.state := by
  intro k
  have metadata : (a.state.layout.methods.hard k).β = (s.layout.methods.hard k).β := by
    cases kind <;> cases k <;> rfl
  refine ⟨metadata.trans (before k).1, ?_⟩
  by_cases same : k = kind
  · subst k
    have method : a.state.layout.methods.hard kind = a.method := by cases kind <;> rfl
    refine Or.inr (Or.inr ⟨live, Or.inr ⟨a.bin, a.maintains_current, ?_, ?_⟩⟩)
    · intro x member
      rw [method] at member ⊢
      change x ∈ a.x :: (s.layout.methods.hard kind).state.active at member
      rw [a.active_empty] at member
      have same : x = a.x := by simpa using member
      subst x
      change (kind.quota (s.layout.methods.hard kind).state.schedule.phase : ℝ) * a.x ≤ _
      rw [a.phase]
      exact bound
    · unfold HardLocation
      rw [method]
      change (s.layout.methods.hard kind).state.schedule.phase = .outside → _
      rw [a.phase]
      intro impossible; cases impossible
  · have method : a.state.layout.methods.hard k = s.layout.methods.hard k := by
      cases kind <;> cases k <;> first | exact False.elim (same rfl) | rfl
    apply (before k).2.transport (t := a.state) rfl method
    · intro klive; exact Function.update_of_ne (live_table_ne klive live same) _ _
    · intro klive b binding
      exact binding.after_other_hardStart (live_table_ne klive live same) a

theorem HardReady.after_advance (before : HardReady initial capacity β₀ s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    {kind : HardKind} (a : HardAdvance initial capacity ignored s kind) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ {a.bin})
      (BinPool.touch s.base.physical.pool a.bin) pool)
    (live : hardLive s.base.table.stage kind)
    (location : HardLocation initial ε β₀ s.base.table.stage kind a.next.phase a.bin) :
    HardReady initial capacity β₀ (a.state pool) := by
  intro k
  have metadata : ((a.state pool).layout.methods.hard k).β = (s.layout.methods.hard k).β := by
    cases kind <;> cases k <;> rfl
  refine ⟨metadata.trans (before k).1, ?_⟩
  by_cases same : k = kind
  · subst k
    have method : (a.state pool).layout.methods.hard kind = a.method := by cases kind <;> rfl
    refine Or.inr (Or.inr ⟨live, Or.inr ⟨a.bin, a.maintains_current batch, ?_, ?_⟩⟩)
    · intro x member
      rw [method] at member ⊢
      change x ∈ [a.x] at member
      have same : x = a.x := by simpa using member
      subst x
      have product := mul_le_mul_of_nonneg_left a.size (show (0 : ℝ) ≤ (kind.quota a.next.phase : ℝ) from Nat.cast_nonneg _)
      exact le_trans product (by linarith [a.capacityQuota])
    · unfold HardLocation
      rw [method]
      exact location
  · have method : (a.state pool).layout.methods.hard k = s.layout.methods.hard k := by
      cases kind <;> cases k <;> first | exact False.elim (same rfl) | rfl
    apply (before k).2.transport (t := a.state pool) rfl method
    · intro klive; exact Function.update_of_ne (live_table_ne klive live same) _ _
    · intro klive b binding
      exact binding.after_other_hardAdvance tracked (live_table_ne klive live same) a pool batch

end
end BinStretching.FillUpPolicy
