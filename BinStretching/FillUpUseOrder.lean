module

public import BinStretching.FillUpSelectionOrder

/-! # The order in which physical bins first receive fill-up items

Already completed initial bins precede the fill-up openings. A physical
bin is appended only on its first insertion; promotions and stage changes
do not reorder the search list.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

def Operation.packedBin {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (op : Operation initial capacity ignored ε s items t) : Option (Fin m) :=
  match op with
  | .ffPack a => some ((s.layout.ffBinding _).address ⟨a.j.val, a.opened⟩)
  | .ffOpen a _ _ _ | .mixed a => some a.bin
  | .retained _ b _ _ _ _ _ => some b
  | .hardPack a => some a.current
  | .hardStart a | .hardAdvance a _ _ | .immediate a _ _ => some a.bin
  | _ => none

def recordUse {m : ℕ} (before : List (Fin m)) (bin : Option (Fin m)) : List (Fin m) :=
  match bin with
  | none => before
  | some b => if b ∈ before then before else before ++ [b]

theorem Operation.touched_exact {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    {s t : State m ε ignored} {items : List ℝ}
    (op : Operation initial capacity ignored ε s items t) (b : Fin m) :
    b ∈ t.base.physical.pool.touched ↔ b ∈ s.base.physical.pool.touched ∨ op.packedBin = some b := by
  cases op with
  | ffOpen a role pool batch | hardAdvance a pool batch | immediate a pool batch =>
    change b ∈ pool.touched ↔ _
    rw [batch.summary.2.2]
    simp [BinPool.touch, Operation.packedBin, or_comm, eq_comm]
  | stageTwo stage pool batch | stageThree stage pool batch =>
    change b ∈ pool.touched ↔ _
    rw [batch.summary.2.2]
    simp [Operation.packedBin]
  | promote pool batch =>
    change b ∈ pool.touched ↔ _
    rw [batch.summary.2.1]
    simp [Operation.packedBin]
  | replan | stageFour | finishFunding => simp [Operation.packedBin]; rfl
  | ffPack | mixed | retained | hardPack | hardStart =>
    simp [Operation.packedBin, FFPacking.state, State.ffPacked, MixedInsertion.state, State.retained,
      HardPacking.state, HardStart.state, FillUpExecution.packed, BinPool.touch, or_comm, eq_comm]

/-- Starting-phase first-use order for the already completed bins. -/
structure InitialOrder {m : ℕ} (unused : Finset (Fin m)) where
  bins : List (Fin m)
  nodup : bins.Nodup
  members : ∀ b, b ∈ bins ↔ b ∉ unused

noncomputable def InitialOrder.fixed {m : ℕ} (unused : Finset (Fin m)) : InitialOrder unused :=
  ⟨(Finset.univ \ unused).toList, Finset.nodup_toList _, by intro b; simp⟩

inductive UseHistory {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε : ℝ)
    (unused special sources : Finset (Fin m)) : List ℝ → State m ε ignored → List (Fin m) → Prop
  | initial (layout : Layout ε ignored (FillUpExecution.initial unused special ignored initialΦ).physical.packing)
      (empty : ∀ k, layout.owned k = ∅) (order : InitialOrder unused) :
      UseHistory initial capacity ignored initialΦ ε unused special sources []
        ⟨FillUpExecution.initial unused special ignored initialΦ, StageOneFunding.initial sources, layout⟩
        order.bins
  | next {xs items s t order}
      (previous : UseHistory initial capacity ignored initialΦ ε unused special sources xs s order)
      (op : Operation initial capacity ignored ε s items t) (physical : op.PhysicalChoices) :
      UseHistory initial capacity ignored initialΦ ε unused special sources (items ++ xs) t (recordUse order op.packedBin)

theorem PhysicalMethodRun.use_history_from {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (run : PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources xs s)
    (initialOrder : InitialOrder unused) :
    ∃ order, UseHistory initial capacity ignored initialΦ ε unused special sources xs s order ∧
      (xs = [] → order = initialOrder.bins) := by
  induction run with
  | initial layout empty => exact ⟨_, .initial layout empty initialOrder, fun _ => rfl⟩
  | next previous op physical ih =>
    obtain ⟨order, before, empty⟩ := ih
    refine ⟨_, .next before op physical, ?_⟩
    intro nil
    obtain ⟨itemsNil, xsNil⟩ := List.append_eq_nil_iff.mp nil
    have noPacking : op.packedBin = none := by
      cases op <;> simp_all [Operation.packedBin]
    simp only [recordUse, noPacking, empty xsNil]

end BinStretching.RuleOne.Controller

namespace BinStretching.BinPool

theorem Step.untouched_unused {m : ℕ} {s t : State m} (step : Step s t)
    (b : Fin m) (member : b ∈ s.unused) (untouched : b ∉ t.touched) : b ∈ t.unused := by
  cases step with
  | touch | promote => exact member
  | removeSpecial c _ _ ht | removeOutside c _ _ ht =>
    exact Finset.mem_erase.mpr ⟨fun he => untouched (he ▸ ht), member⟩

theorem Steps.untouched_unused {m : ℕ} {s t : State m} (steps : Steps s t) :
    ∀ b ∈ s.unused, b ∉ t.touched → b ∈ t.unused := by
  induction steps with
  | refl => intro b member _; exact member
  | next previous step ih =>
    intro b member untouched
    exact step.untouched_unused b (ih b member (fun ht => untouched (step.touched_mono ht))) untouched

end BinStretching.BinPool

namespace BinStretching.RuleOne.Controller

theorem UseHistory.run {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored} {order : List (Fin m)}
    (history : UseHistory initial capacity ignored initialΦ ε unused special sources xs s order) :
    PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources xs s := by
  induction history with
  | initial layout empty order => exact .initial layout empty
  | next previous op physical ih => exact .next ih op physical

end BinStretching.RuleOne.Controller
