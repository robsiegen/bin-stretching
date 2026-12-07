module

public import BinStretching.FillUpLargeInvariant

/-! # Bin and weight charges computed from the actual method records -/

@[expose] public section

namespace BinStretching.RuleOne

open scoped BigOperators

def Methods.binCharge {ε : ℝ} (a : Methods ε) : Family → ℕ
  | .inl k => (a.ff k).state.opened
  | .inr (.inl k) => (a.hard k).removed
  | .inr (.inr _) => a.immediate.length

def Methods.largeCharge {ε : ℝ} (a : Methods ε) : Family → ℕ
  | .inl .large => (a.ff .large).state.opened
  | .inr (.inl .quarterPlus) => 0
  | .inr (.inl k) => (a.hard k).items.length
  | _ => 0

theorem strict_large_weight_sum {ε : ℝ} (hε : Admissible ε) (xs : List ℝ)
    (sizes : ∀ x ∈ xs, 6 + 2 * ε < x) :
    (xs.map (largeWeight ε)).sum = 4 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := Starting.largeWeight_large hε (sizes x (by simp))
    have rest := ih (fun y hy => sizes y (List.mem_cons_of_mem _ hy))
    simp [first, rest, Nat.mul_add, Nat.add_comm]

theorem FFMethod.large_opened_weight {ε : ℝ} (hε : Admissible ε) (a : FFMethod ε .large)
    (sizes : ∀ i x, x ∈ a.state.own i → 6 + 2 * ε < x) :
    4 * a.state.opened ≤ a.itemWeight (largeWeight ε) := by
  have point (i : Fin a.state.opened) : 4 ≤
      ((a.state.own ⟨i.val, i.isLt.trans_le a.run.shape.1⟩).map (largeWeight ε)).sum := by
    rw [strict_large_weight_sum hε _ (sizes _)]
    have nonempty := a.run.shape.2.2.1 ⟨i.val, i.isLt.trans_le a.run.shape.1⟩ i.isLt
    have positive : 0 < (a.state.own ⟨i.val, i.isLt.trans_le a.run.shape.1⟩).length := List.length_pos_iff.mpr nonempty
    omega
  simpa [FFMethod.itemWeight, Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)

theorem StrictLarge.charges_le {ε : ℝ} {a : Methods ε} (sizes : StrictLarge a) (hε : Admissible ε) :
    4 * (∑ k, a.largeCharge k) ≤ ∑ k, a.itemWeight (largeWeight ε) k := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rcases k with k | (k | k)
  · cases k <;> simp only [Methods.largeCharge, Methods.itemWeight, Nat.mul_zero, Nat.zero_le]
    exact (a.ff .large).large_opened_weight hε sizes.1
  · cases k <;> simp only [Methods.largeCharge, Methods.itemWeight, Nat.mul_zero, Nat.zero_le]
    all_goals exact le_of_eq (strict_large_weight_sum hε _ (sizes.2 _ (by decide))).symm
  · simp [Methods.largeCharge]

theorem Layout.binCharge_le {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (layout : Layout ε ignored physical) (k : Family) : layout.methods.binCharge k ≤ (layout.owned k).card := by
  rcases k with k | (k | k)
  · simp [Methods.binCharge, Layout.owned, FFBinding.owned]
  · have subset : Finset.univ.map (layout.hardClosed k) ⊆ layout.hardOwned k := by
      intro b member
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp member
      exact layout.hardClosed_owned k i
    simpa only [Methods.binCharge, Layout.owned, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      using Finset.card_le_card subset
  · simp [Methods.binCharge, Layout.owned]

namespace Controller

theorem MethodRun.bin_charge_budget {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (run : MethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε) :
    (∑ k, s.layout.methods.binCharge k) ≤ unused.card :=
  (Finset.sum_le_sum (fun k _ => s.layout.binCharge_le k)).trans (run.owned_bin_budget hε)

end Controller
end BinStretching.RuleOne

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller
open scoped BigOperators

theorem Result.bin_charge_budget {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder) :
    (∑ k, result.final.prepared.state.layout.methods.binCharge k) ≤ unused.card :=
  result.final.prepared.run.toMethodRun.bin_charge_budget result.assumptions.admissible

theorem Result.large_charge_budget {m : ℕ} {initial : Fin m → ℝ} {credit : InitialCredit m}
    {initialΦ ε : ℝ} {unused : Finset (Fin m)} {classes : Classes m} {input : List ℝ}
    {initialOrder : InitialOrder unused}
    (result : Result initial credit initialΦ ε unused classes input initialOrder) :
    4 * (∑ k, result.final.prepared.state.layout.methods.largeCharge k) ≤
      (input.map (largeWeight ε)).sum := by
  have method := result.strict_large.charges_le result.assumptions.admissible
  have physical := result.final.prepared.run.toMethodRun.item_weight_budget result.assumptions.admissible (largeWeight ε)
  have conserved := result.input_conserved
  have inputBound : (result.consumed.map (largeWeight ε)).sum ≤ (input.map (largeWeight ε)).sum := by
    conv_rhs => rw [conserved]
    simp only [List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
    omega
  exact method.trans (physical.trans inputBound)

end BinStretching.FillUpPolicy
