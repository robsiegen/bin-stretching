module

public import BinStretching.CombinedCredit
public import BinStretching.OrderedPrefixBounds
public import BinStretching.BinPoolHistory

/-!
# Disjoint physical accounts for the packing methods

Ownership is by the method that opened the bin, irrespective of the types
of later items. The bindings below identify complete physical lists (or
tracked sublists, preserving multiplicities), rather than postulating a
volume inequality. Source credits remain a separate account.
-/

@[expose] public section

namespace BinStretching

open scoped BigOperators

theorem CreditedPacking.Run.binCredit_nonneg {m : ℕ}
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ} {xs : List ℝ}
    {s : CreditedPacking.State m} (h : CreditedPacking.Run initial capacity ignored initialΦ xs s)
    (hi : ∀ i, 0 ≤ ignored i) (i : Fin m) : 0 ≤ CreditedPacking.binCredit ignored s i := by
  have hn := List.sum_nonneg (h.bin_nonneg i)
  rw [CreditedPacking.binCredit, h.ignored_eq i]
  split_ifs <;> linarith [hi i]

theorem CreditedPacking.Run.load_le_credit {m : ℕ}
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ} {xs : List ℝ}
    {s : CreditedPacking.State m} (h : CreditedPacking.Run initial capacity ignored initialΦ xs s)
    (hi : ∀ i, 0 ≤ ignored i) (i : Fin m) :
    (s.bins i).sum ≤ CreditedPacking.binCredit ignored s i := by
  rw [CreditedPacking.binCredit, h.ignored_eq i]
  split_ifs <;> linarith [hi i]

namespace RuleOne

structure FFBinding {m n keep : ℕ} {capacity upper : Fin n → ℝ}
    {localState : OrderedFirstFit.State n} (run : OrderedFirstFit.Run keep capacity upper localState)
    (released : Fin n → ℝ) (ignored : Fin m → ℝ) (physical : CreditedPacking.State m) where
  address : Fin localState.opened ↪ Fin m
  contents : ∀ i, (localState.bins ⟨i.val, i.isLt.trans_le run.shape.1⟩).Sublist (physical.bins (address i))
  credit : ∀ i, released ⟨i.val, i.isLt.trans_le run.shape.1⟩ ≤ ignored (address i)

def FFBinding.owned {m n keep : ℕ} {capacity upper : Fin n → ℝ}
    {s : OrderedFirstFit.State n} {run : OrderedFirstFit.Run keep capacity upper s}
    {released : Fin n → ℝ} {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (b : FFBinding run released ignored physical) : Finset (Fin m) := Finset.univ.map b.address

theorem FFBinding.nonempty {m n keep : ℕ} {capacity upper : Fin n → ℝ}
    {s : OrderedFirstFit.State n} {run : OrderedFirstFit.Run keep capacity upper s}
    {released : Fin n → ℝ} {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (b : FFBinding run released ignored physical) (hc : ∀ i, 0 ≤ capacity i) (i : Fin s.opened) :
    physical.bins (b.address i) ≠ [] := by
  intro he
  have hs := ((run.mixed.invariants hc).2.2.1 ⟨i.val, i.isLt.trans_le run.shape.1⟩).trans (b.contents i)
  rw [he] at hs
  exact run.shape.2.2.1 ⟨i.val, i.isLt.trans_le run.shape.1⟩ i.isLt (List.sublist_nil.mp hs)

theorem FFBinding.volume_le {m n keep : ℕ} {localCapacity upper released : Fin n → ℝ}
    {s : OrderedFirstFit.State n} {run : OrderedFirstFit.Run keep localCapacity upper s}
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ} {xs : List ℝ}
    {physical : CreditedPacking.State m}
    (h : CreditedPacking.Run initial capacity ignored initialΦ xs physical)
    (hc : ∀ i, 0 ≤ localCapacity i) (b : FFBinding run released ignored physical) :
    OrderedFirstFit.volume released s ≤ ∑ i ∈ b.owned, CreditedPacking.binCredit ignored physical i := by
  unfold OrderedFirstFit.volume FFBinding.owned
  rw [Finset.sum_range, Finset.sum_map]
  apply Finset.sum_le_sum
  intro i _
  have him := i.isLt.trans_le run.shape.1
  rw [OrderedFirstFit.atNat_lt _ _ i him]
  have hne := b.nonempty hc i
  have hs := (b.contents i).sum_le_sum (h.bin_nonneg _)
  rw [CreditedPacking.binCredit, h.ignored_eq _, ite_eq_right hne, sub_zero]
  linarith [b.credit i]

/-- Tracked inputs appear with their multiplicities in bins of this owner.
Extra items remain in the physical lists and improve the estimate. -/
structure ItemBinding {m : ℕ} (items : List ℝ) (owned : Finset (Fin m))
    (physical : CreditedPacking.State m) where
  own : Fin m → List ℝ
  contents : ∀ i ∈ owned, (own i).Sublist (physical.bins i)
  inputs : items.Perm (owned.toList.flatMap own)
  used : ∀ i ∈ owned, own i ≠ []

theorem ItemBinding.nonempty {m : ℕ} {items : List ℝ} {owned : Finset (Fin m)}
    {physical : CreditedPacking.State m} (b : ItemBinding items owned physical)
    (i : Fin m) (hi : i ∈ owned) : physical.bins i ≠ [] := by
  intro he
  have hs := b.contents i hi
  rw [he] at hs
  exact b.used i hi (List.sublist_nil.mp hs)

theorem ItemBinding.volume_le {m : ℕ} {items xs : List ℝ} {owned : Finset (Fin m)}
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ} {physical : CreditedPacking.State m}
    (h : CreditedPacking.Run initial capacity ignored initialΦ xs physical) (hi : ∀ i, 0 ≤ ignored i)
    (b : ItemBinding items owned physical) :
    items.sum ≤ ∑ i ∈ owned, CreditedPacking.binCredit ignored physical i := by
  have flat (l : List (Fin m)) : (l.flatMap b.own).sum = (l.map (fun i => (b.own i).sum)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  rw [b.inputs.sum_eq, flat]
  have hs : (owned.toList.map (fun i => (b.own i).sum)).sum = ∑ i ∈ owned, (b.own i).sum := by
    simp
  rw [hs]
  exact Finset.sum_le_sum (fun i hi' => ((b.contents i hi').sum_le_sum (h.bin_nonneg i)).trans
    (h.load_le_credit hi i))

theorem disjoint_volume {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ} {xs : List ℝ}
    {physical : CreditedPacking.State m}
    (h : CreditedPacking.Run initial capacity ignored initialΦ xs physical) (hi : ∀ i, 0 ≤ ignored i)
    (owned : κ → Finset (Fin m)) (separate : Pairwise (fun i j => Disjoint (owned i) (owned j))) :
    (∑ k, ∑ i ∈ owned k, CreditedPacking.binCredit ignored physical i) ≤ physical.V := by
  classical
  rw [← h.binCredit_sum hi, ← Finset.sum_biUnion (fun i _ j _ hij => separate hij)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => h.binCredit_nonneg hi i)

theorem histories_disjoint {m : ℕ} {unused special : Finset (Fin m)}
    {s : BinPool.State m} (h : BinPool.Reachable unused special s) :
    Disjoint s.closedSpecial s.closedOutside := by
  induction h with
  | initial => simp [BinPool.initial]
  | @step s t previous step ih =>
    cases step with
    | touch => exact ih
    | promote => exact ih
    | removeSpecial b hu hd ht =>
      exact Finset.disjoint_insert_left.mpr ⟨fun hb => Finset.disjoint_left.mp previous.closed.2.1 hu hb, ih⟩
    | removeOutside b hu hd ht =>
      exact Finset.disjoint_insert_right.mpr ⟨fun hb => Finset.disjoint_left.mp previous.closed.1 hu hb, ih⟩

/-- The physical histories are covered by ordinary method closures and
the actual forced-removal set. The count bound follows from this coverage. -/
theorem removed_count {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {unused special : Finset (Fin m)} {s : BinPool.State m}
    (h : BinPool.Reachable unused special s) (closed : κ → Finset (Fin m))
    (count : κ → ℕ) (forced : Finset (Fin m))
    (covers : s.closedSpecial ∪ s.closedOutside ⊆ forced ∪ Finset.univ.biUnion closed)
    (sizes : ∀ k, (closed k).card ≤ count k) :
    s.removedSpecial + s.removedOutside ≤ forced.card + ∑ k, count k := by
  have hs := Finset.card_le_card covers
  rw [Finset.card_union_of_disjoint (histories_disjoint h), h.closed.2.2.1, h.closed.2.2.2] at hs
  have hu := Finset.card_union_le forced (Finset.univ.biUnion closed)
  have hb : (Finset.univ.biUnion closed).card ≤ ∑ k, count k :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun k _ => sizes k))
  omega

end RuleOne
end BinStretching
