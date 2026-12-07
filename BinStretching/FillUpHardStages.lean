module

public import BinStretching.FillUpHardChanges

/-! # Quota records through the three stage boundaries -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

theorem HardRecord.stage_continue {m : ℕ} {ε β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {kind : HardKind} (old : HardRecord initial capacity β₀ s kind)
    (method : t.layout.methods.hard kind = s.layout.methods.hard kind)
    (done : retired s.base.table.stage kind ↔ retired t.base.table.stage kind)
    (waiting : dormant s.base.table.stage kind ↔ dormant t.base.table.stage kind)
    (threshold : beta ε β₀ s.base.table.stage ≤ beta ε β₀ t.base.table.stage)
    (active : t.base.table.active kind.tableKind = s.base.table.active kind.tableKind)
    (bindings : ∀ b, HardCurrent s kind b → HardCurrent t kind b) :
    HardRecord initial capacity β₀ t kind := by
  rcases old with hd | hw | ⟨hl, he | ⟨b, binding, bounds, location⟩⟩
  · exact Or.inl (done.mp hd)
  · refine Or.inr (Or.inl ⟨waiting.mp hw.1, ?_⟩)
    simpa only [HardEmpty, method] using hw.2
  · refine Or.inr (Or.inr ⟨⟨fun h => hl.1 (waiting.mpr h), fun h => hl.2 (done.mpr h)⟩,
      Or.inl ⟨?_, active.trans he.2⟩⟩)
    simpa only [HardEmpty, method] using he.1
  · refine Or.inr (Or.inr ⟨⟨fun h => hl.1 (waiting.mpr h), fun h => hl.2 (done.mpr h)⟩,
      Or.inr ⟨b, bindings b binding, ?_, ?_⟩⟩)
    · simpa only [HardBounds, method] using bounds
    · unfold HardLocation at location ⊢
      rw [method]
      intro phase
      have h := location phase
      split_ifs with same
      · rw [ite_eq_left same] at h
        exact h.trans threshold
      · simpa only [ite_eq_right same] using h

section

variable {m : ℕ} {ε β₀ : ℝ} {initial capacity ignored : Fin m → ℝ} {s : State m ε ignored}

theorem HardReady.stage_two (before : HardReady initial capacity β₀ s)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    (stage : s.base.table.stage = .one) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active .quarter ∪ s.base.table.active .large)
      s.base.physical.pool pool) :
    HardReady initial capacity β₀ (s.cleared (FillUpStages.toTwo s.base.table) pool) := by
  intro kind
  refine ⟨(before kind).1, ?_⟩
  apply (before kind).2.stage_continue (t := s.cleared (FillUpStages.toTwo s.base.table) pool) rfl
  · change retired s.base.table.stage kind ↔ retired .two kind
    rw [stage]; cases kind <;> simp [retired]
  · change dormant s.base.table.stage kind ↔ dormant .two kind
    rw [stage]; cases kind <;> simp [dormant]
  · change beta ε β₀ s.base.table.stage ≤ beta ε β₀ .two
    rw [stage]; exact le_rfl
  · cases kind <;> rfl
  · intro b binding
    have he : ({FillUpStages.Kind.quarter, .large} : Finset FillUpStages.Kind).biUnion s.base.table.active =
        s.base.table.active .quarter ∪ s.base.table.active .large := by ext i; simp
    exact binding.after_clear tracked {.quarter, .large} (by cases kind <;> decide)
      _ rfl (he ▸ batch)

theorem HardReady.stage_three (before : HardReady initial capacity β₀ s) (hε : Admissible ε)
    (tracked : PhysicalPool.Tracks s.base.table s.base.physical)
    (stage : s.base.table.stage = .two) (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active .largePlus) s.base.physical.pool pool) :
    HardReady initial capacity β₀ (s.cleared (FillUpStages.toThree s.base.table s.base.physical.pool.special) pool) := by
  intro kind
  refine ⟨(before kind).1, ?_⟩
  cases kind with
  | largePlusBefore => exact Or.inl ⟨rfl, Or.inl rfl⟩
  | largePlusAfter =>
    have old := (before .largePlusAfter).2
    have waiting : HardEmpty s .largePlusAfter := by
      rcases old with done | waiting | ⟨live, _⟩
      · simp [retired] at done
      · exact waiting.2
      · exact False.elim (live.1 ⟨rfl, Or.inr stage⟩)
    exact Or.inr (Or.inr ⟨by simp [hardLive, dormant, retired, State.cleared, FillUpStages.toThree],
      Or.inl ⟨waiting, rfl⟩⟩)
  | quarterPlus | largeMinus =>
    apply (before _).2.stage_continue (t := s.cleared (FillUpStages.toThree s.base.table s.base.physical.pool.special) pool) rfl
    · simp [retired]
    · simp [dormant]
    · change beta ε β₀ s.base.table.stage ≤ betaThree ε β₀
      rw [stage]
      exact beta_increases hε
    · rfl
    · intro b binding
      have he : ({FillUpStages.Kind.largePlus} : Finset FillUpStages.Kind).biUnion s.base.table.active =
          s.base.table.active .largePlus := by ext i; simp
      exact binding.after_clear tracked {.largePlus} (by decide) _ rfl (he ▸ batch)

theorem HardReady.stage_four (before : HardReady initial capacity β₀ s)
    (stage : s.base.table.stage = .three) :
    HardReady initial capacity β₀ (s.cleared (FillUpStages.toFour s.base.table) s.base.physical.pool) := by
  intro kind
  refine ⟨(before kind).1, ?_⟩
  apply (before kind).2.stage_continue (t := s.cleared (FillUpStages.toFour s.base.table) s.base.physical.pool) rfl
  · change retired s.base.table.stage kind ↔ retired .four kind
    rw [stage]; cases kind <;> simp [retired]
  · change dormant s.base.table.stage kind ↔ dormant .four kind
    rw [stage]; cases kind <;> simp [dormant]
  · change beta ε β₀ s.base.table.stage ≤ beta ε β₀ .four
    rw [stage]; exact le_rfl
  · rfl
  · intro b binding
    exact ⟨binding.owned, binding.unclosed, binding.active, binding.contents, binding.phase⟩

end
end BinStretching.FillUpPolicy

namespace BinStretching.RuleOne.Controller

open FillUpPolicy

def Operation.HardChoices {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (β₀ : ℝ) {s t : State m ε ignored} {items : List ℝ}
    (op : Operation initial capacity ignored ε s items t) : Prop :=
  match op with
  | .hardPack (kind := kind) _ => hardLive s.base.table.stage kind
  | .hardStart (kind := kind) a => hardLive s.base.table.stage kind ∧
      (kind.quota .special : ℝ) * a.x ≤ capacity a.bin - initial a.bin
  | .hardAdvance (kind := kind) a _ _ => hardLive s.base.table.stage kind ∧
      HardLocation initial ε β₀ s.base.table.stage kind a.next.phase a.bin
  | _ => True

theorem Operation.preserves_hard {m : ℕ} {ε initialΦ β₀ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs items : List ℝ} {s t : State m ε ignored}
    (op : Operation initial capacity ignored ε s items t)
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε)
    (before : HardReady initial capacity β₀ s) (choices : op.HardChoices β₀) :
    HardReady initial capacity β₀ t := by
  by_cases nonhard : FillUpPolicy.Operation.NonHard op
  · exact (FillUpPolicy.Operation.hard_transport op h nonhard).ready before
  cases op with
  | hardPack a => exact before.after_pack h a choices
  | hardStart a => exact before.after_start a choices.1 choices.2
  | hardAdvance a pool batch => exact before.after_advance h.components.1.tracked a pool batch choices.1 choices.2
  | stageTwo stage pool batch => exact before.stage_two h.components.1.tracked stage pool batch
  | stageThree stage pool batch => exact before.stage_three hε h.components.1.tracked stage pool batch
  | stageFour stage => exact before.stage_four stage
  | _ => exact False.elim (nonhard trivial)

end BinStretching.RuleOne.Controller
