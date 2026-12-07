module

public import BinStretching.FillUpComplete

/-! # Restricting fill-up data to an ordered subset of available bins -/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne.Controller
open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def restrictSet {m n : ℕ} (index : Fin n → Fin m) (bins : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => index i ∈ bins)

@[simp] theorem mem_restrictSet {m n : ℕ} (index : Fin n → Fin m) (bins : Finset (Fin m)) (i : Fin n) :
    i ∈ restrictSet index bins ↔ index i ∈ bins := by simp [restrictSet]

theorem card_restrictSet {m n : ℕ} (index : Fin n ↪ Fin m) (bins : Finset (Fin m))
    (covered : ∀ b ∈ bins, ∃ i, index i = b) : (restrictSet index bins).card = bins.card := by
  have image : (restrictSet index bins).image index = bins := by
    ext b
    simp only [Finset.mem_image, mem_restrictSet]
    constructor
    · rintro ⟨i, member, rfl⟩; exact member
    · intro member; obtain ⟨i, rfl⟩ := covered b member; exact ⟨i, member, rfl⟩
  calc
    (restrictSet index bins).card = ((restrictSet index bins).image index).card :=
      (Finset.card_image_iff.mpr index.injective.injOn).symm
    _ = bins.card := congrArg Finset.card image

noncomputable def restrictCredit {m n : ℕ} (index : Fin n → Fin m) (credit : InitialCredit m) : InitialCredit n where
  ignored i := credit.ignored (index i)
  firstUse := restrictSet index credit.firstUse
  sources := restrictSet index credit.sources
  nonneg i := credit.nonneg (index i)
  separate := by
    apply Finset.disjoint_left.mpr
    intro i first source
    exact Finset.disjoint_left.mp credit.separate ((mem_restrictSet _ _ _).mp first) ((mem_restrictSet _ _ _).mp source)
  unit i member := credit.unit (index i) ((mem_restrictSet _ _ _).mp member)

@[simp] theorem restrictCredit_first {m n : ℕ} (index : Fin n → Fin m) (credit : InitialCredit m) (i : Fin n) :
    (restrictCredit index credit).first i = credit.first (index i) := by
  simp [InitialCredit.first, restrictCredit]

theorem restrictCredit_total_le {m n : ℕ} (index : Fin n ↪ Fin m) (credit : InitialCredit m) :
    (∑ i, (restrictCredit index credit).ignored i) ≤ ∑ b, credit.ignored b := by
  change (∑ i, credit.ignored (index i)) ≤ _
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => credit.nonneg b)

noncomputable def restrictClasses {m n : ℕ} (index : Fin n → Fin m) (classes : Classes m) : Classes n where
  pairs := restrictSet index classes.pairs
  lowKinds := restrictSet index classes.lowKinds
  empty := restrictSet index classes.empty
  marked := restrictSet index classes.marked
  accounting i := classes.accounting (index i)
  betaInitial := classes.betaInitial

theorem Geometry.restrict {m n : ℕ} {ε : ℝ} {initial ignored : Fin m → ℝ}
    {unused : Finset (Fin m)} {classes : Classes m}
    (geometry : Geometry ε initial ignored unused classes) (index : Fin n ↪o Fin m) :
    Geometry ε (initial ∘ index) (ignored ∘ index) (restrictSet index unused) (restrictClasses index classes) := by
  constructor
  · intro i; exact geometry.nonneg _
  · intro i; exact geometry.ignoredNonneg _
  · intro i member; exact geometry.initialBound _ ((mem_restrictSet _ _ _).mp member)
  · intro i member; exact geometry.countedBound _ ((mem_restrictSet _ _ _).mp member)
  · intro i member notPair
    exact geometry.otherBound _ ((mem_restrictSet _ _ _).mp member) ((mem_restrictSet _ _ _).not.mp notPair)
  · intro i member; exact geometry.emptyZero _ ((mem_restrictSet _ _ _).mp member)
  · apply Finset.disjoint_left.mpr
    intro i empty pair
    exact Finset.disjoint_left.mp geometry.emptyNotPair ((mem_restrictSet _ _ _).mp empty) ((mem_restrictSet _ _ _).mp pair)
  · intro i member; exact geometry.lowBound _ ((mem_restrictSet _ _ _).mp member)
  · exact geometry.betaBound
  · intro a ha b hb order
    exact geometry.clippedOrder _ ((mem_restrictSet _ _ _).mp ha) _ ((mem_restrictSet _ _ _).mp hb) (index.monotone order)
  · intro a ha he b hb order
    exact (mem_restrictSet _ _ _).mpr (geometry.emptySuffix _ ((mem_restrictSet _ _ _).mp ha)
      ((mem_restrictSet _ _ _).mp he) _ ((mem_restrictSet _ _ _).mp hb) (index.monotone order))

/-- A partial inverse deletes unavailable bins without changing the order of the rest. -/
noncomputable def restrictIndex {m n : ℕ} (index : Fin n ↪ Fin m) (b : Fin m) : Option (Fin n) :=
  if member : ∃ i, index i = b then some (Classical.choose member) else none

theorem restrictIndex_eq_some {m n : ℕ} (index : Fin n ↪ Fin m) (b : Fin m) (i : Fin n) :
    restrictIndex index b = some i ↔ index i = b := by
  unfold restrictIndex
  split_ifs with member
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact Classical.choose_spec member
    · intro eq; exact index.injective ((Classical.choose_spec member).trans eq.symm)
  · constructor
    · intro impossible; cases impossible
    · intro eq; exact False.elim (member ⟨i, eq⟩)

noncomputable def restrictOrder {m n : ℕ} (index : Fin n ↪ Fin m) (order : List (Fin m)) : List (Fin n) :=
  order.filterMap (restrictIndex index)

theorem mem_restrictOrder {m n : ℕ} (index : Fin n ↪ Fin m) (order : List (Fin m)) (i : Fin n) :
    i ∈ restrictOrder index order ↔ index i ∈ order := by
  simp [restrictOrder, List.mem_filterMap, restrictIndex_eq_some]

theorem map_restrictOrder {m n : ℕ} (index : Fin n ↪ Fin m) (order : List (Fin m)) :
    (restrictOrder index order).map index = order.filter (fun b => decide (∃ i, index i = b)) := by
  induction order with
  | nil => rfl
  | cons b tail ih =>
    by_cases member : ∃ i, index i = b
    · have choice : restrictIndex index b = some (Classical.choose member) := by
        simp [restrictIndex, member]
      simpa only [restrictOrder, List.filterMap_cons, choice, List.map_cons,
        List.filter_cons, member, decide_true, ite_true, Classical.choose_spec member] using
        congrArg (List.cons b) ih
    · have choice : restrictIndex index b = none := by simp [restrictIndex, member]
      simpa only [restrictOrder, List.filterMap_cons, choice, List.filter_cons, member,
        decide_false, Bool.false_eq_true, ite_false] using ih

noncomputable def InitialOrder.restrict {m n : ℕ} {unused : Finset (Fin m)}
    (order : InitialOrder unused) (index : Fin n ↪ Fin m) : InitialOrder (restrictSet index unused) where
  bins := restrictOrder index order.bins
  nodup := by
    have mapped : ((restrictOrder index order.bins).map index).Nodup := by
      rw [map_restrictOrder]
      exact order.nodup.filter _
    exact mapped.of_map
  members i := by rw [mem_restrictOrder, order.members, mem_restrictSet]

end BinStretching.FillUpPolicy
