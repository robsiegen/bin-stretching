module

public import BinStretching.FillUpQuarterCoverage

/-! # Joint low-bin and empty-bin counts use disjoint outside groups

The target sets in these lemmas must be disjoint and lie beyond a surviving
untouched outside bin. Their stage-specific construction is separate.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

/-- Combine disjoint targets before using the single allowance for an active bin. -/
theorem disjoint_targets_beyond {m limit : ℕ} (barrier : Fin m)
    (low empty owned : Finset (Fin m)) (separate : Disjoint low empty)
    (lowBeyond : ∀ b ∈ low, barrier < b) (emptyBeyond : ∀ b ∈ empty, barrier < b)
    (bound : (owned.filter (barrier < ·)).card ≤ limit) :
    (low ∩ owned).card + (empty ∩ owned).card ≤ limit := by
  have disjoint : Disjoint (low ∩ owned) (empty ∩ owned) := by
    apply Finset.disjoint_left.mpr
    intro b first second
    exact Finset.disjoint_left.mp separate (Finset.mem_inter.mp first).1 (Finset.mem_inter.mp second).1
  rw [← Finset.card_union_of_disjoint disjoint]
  apply (Finset.card_le_card ?_).trans bound
  intro b member
  rcases Finset.mem_union.mp member with first | second
  · obtain ⟨hl, ho⟩ := Finset.mem_inter.mp first
    exact Finset.mem_filter.mpr ⟨ho, lowBeyond b hl⟩
  · obtain ⟨he, ho⟩ := Finset.mem_inter.mp second
    exact Finset.mem_filter.mpr ⟨ho, emptyBeyond b he⟩

/-- Every initially empty bin lies strictly after a surviving nonempty bin. -/
theorem Result.empty_beyond {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (nonempty : barrier ∉ classes.empty) : ∀ b ∈ classes.empty, barrier < b := by
  have run := result.final.prepared.run.toMethodRun
  have origin := (run.invariants result.assumptions.admissible).1.invariants.1.from_initial.pool_steps.unused_subset
  have barrierUnused := origin (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp witness).1).1
  intro b empty
  by_contra no
  exact nonempty (result.assumptions.geometry.emptySuffix b (result.assumptions.emptyInitial empty)
    empty barrier barrierUnused (le_of_not_gt no))

theorem Result.hard_joint_targets {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (low empty : Finset (Fin m)) (separate : Disjoint low empty)
    (lowBeyond : ∀ b ∈ low, barrier < b) (emptyBeyond : ∀ b ∈ empty, barrier < b)
    (kind : HardKind) :
    (low ∩ result.final.prepared.state.layout.hardOwned kind).card +
      (empty ∩ result.final.prepared.state.layout.hardOwned kind).card ≤
      (result.final.prepared.state.layout.methods.hard kind).state.schedule.outside + 1 := by
  have hard := result.final.prepared.run.toMethodRun.hard_beyond
    result.assumptions.admissible result.assumptions.subset result.assumptions.ordered barrier witness kind
  have slots : (result.final.prepared.state.layout.methods.hard kind).state.schedule.outsideOpened ≤
      (result.final.prepared.state.layout.methods.hard kind).state.schedule.outside + 1 := by
    unfold GroupSchedule.State.outsideOpened
    split_ifs <;> omega
  exact disjoint_targets_beyond barrier low empty _ separate lowBeyond emptyBeyond (hard.trans slots)

theorem Result.quarter_beyond_count {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool) :
    ((result.final.prepared.state.layout.owned (.inl .quarterMinus)).filter (barrier < ·)).card ≤
      (result.final.prepared.state.layout.methods.ff .quarterMinus).state.opened / 4 := by
  classical
  let s := result.final.prepared.state
  let indices := (Finset.univ : Finset (Fin (s.layout.methods.ff .quarterMinus).state.opened)).filter (fun i => i.val % 4 = 3)
  have quarter := result.final.prepared.run.toMethodRun.quarter_beyond result.assumptions.admissible
    result.assumptions.subset result.assumptions.ordered barrier witness
  have subset : (s.layout.owned (.inl .quarterMinus)).filter (barrier < ·) ⊆
      indices.map (s.layout.ffBinding .quarterMinus).address := by
    intro b member
    obtain ⟨owned, later⟩ := Finset.mem_filter.mp member
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp owned
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, quarter i later⟩, rfl⟩
  have bound := Finset.card_le_card subset
  rw [Finset.card_map] at bound
  exact bound.trans (quarter_positions_card _)

theorem Result.quarter_joint_targets {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder)
    (barrier : Fin m) (witness : barrier ∈ outside result.final.prepared.state.base.physical.pool)
    (low empty : Finset (Fin m)) (separate : Disjoint low empty)
    (lowBeyond : ∀ b ∈ low, barrier < b) (emptyBeyond : ∀ b ∈ empty, barrier < b) :
    (low ∩ result.final.prepared.state.layout.owned (.inl .quarterMinus)).card +
      (empty ∩ result.final.prepared.state.layout.owned (.inl .quarterMinus)).card ≤
      (result.final.prepared.state.layout.methods.ff .quarterMinus).state.opened / 4 :=
  disjoint_targets_beyond barrier low empty _ separate lowBeyond emptyBeyond
    (result.quarter_beyond_count barrier witness)

end BinStretching.FillUpPolicy
