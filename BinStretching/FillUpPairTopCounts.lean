module

public import BinStretching.FillUpHardCoverage
public import BinStretching.StartingTopDonation

/-! # Exact top-weight charges for outside groups, including unfinished groups -/

@[expose] public section

namespace BinStretching

open scoped BigOperators

theorem list_weight_mul_length (w : ℝ → ℕ) (xs : List ℝ) (k : ℕ)
    (lower : ∀ x ∈ xs, k ≤ w x) : k * xs.length ≤ (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := lower x (by simp)
    have rest := ih (fun y member => lower y (List.mem_cons_of_mem _ member))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem GroupSchedule.Reachable.outsideOpened_special {ρ : ℝ} {s : GroupSchedule.State}
    (run : GroupSchedule.Reachable ρ s) : s.outsideOpened ≤ s.special := by
  induction run with
  | initial => simp [GroupSchedule.State.outsideOpened]
  | step previous step ih =>
    cases step <;> simp only [GroupSchedule.State.outsideOpened, reduceCtorEq, ite_true, ite_false, add_zero] at * <;> omega

theorem QuotaGroups.Run.items_lower {ρ lower : ℝ} {quota : GroupSchedule.Phase → ℕ}
    {xs : List ℝ} {s : QuotaGroups.State} (run : QuotaGroups.Run ρ quota lower xs s) :
    ∀ x ∈ xs, lower ≤ x := by
  induction run with
  | empty => simp
  | pack _ x size _ _ ih => simpa only [List.mem_cons, forall_eq_or_imp] using And.intro size ih
  | advance _ _ _ _ x size _ ih => simpa only [List.mem_cons, forall_eq_or_imp] using And.intro size ih

namespace RuleOne

theorem HardMethod.large_opened_top_weight {ε : ℝ} {kind : HardKind}
    (a : HardMethod ε kind) (hε : Admissible ε) (large : kind ≠ .quarterPlus) :
    4 * a.state.schedule.outsideOpened ≤ (a.items.map (topWeight ε)).sum := by
  have quota : kind.quota = largeQuota := by cases kind <;> simp_all [HardKind.quota]
  have itemWeight := list_weight_mul_length (topWeight ε) a.items 2 (fun x member => by
    apply Starting.topWeight_above_nice hε
    have bound := a.run.items_lower x member
    have cap := a.beta_upper
    cases kind <;> simp only [HardKind.lower] at bound
    all_goals first | contradiction | linarith [hε.1])
  have count := a.run.item_count
  rw [quota] at count
  simp only [largeQuota, one_mul] at count
  have partners := a.run.schedule.outsideOpened_special
  cases phase : a.state.schedule.phase
  · simp only [GroupSchedule.State.outsideOpened, phase, reduceCtorEq, ite_false, add_zero] at partners ⊢
    omega
  · have active := List.length_pos_iff.mpr (a.run.outside_nonempty phase)
    simp only [GroupSchedule.State.outsideOpened, phase, ite_true] at partners ⊢
    omega

theorem HardMethod.quarterPlus_opened_top_weight {ε : ℝ} (a : HardMethod ε .quarterPlus)
    (hε : Admissible ε) : 4 * a.state.schedule.outsideOpened ≤ (a.items.map (topWeight ε)).sum + 1 := by
  have itemWeight := list_weight_mul_length (topWeight ε) a.items 1 (fun x member => by
    apply Starting.topWeight_positive
    have bound := a.run.items_lower x member
    change (18 - 2 * ε - a.β) / 3 ≤ x at bound
    linarith [a.beta_upper, hε.1])
  have count := a.run.item_count
  simp only [HardKind.quota, quarterPlusQuota] at count
  have partners := a.run.schedule.outsideOpened_special
  cases phase : a.state.schedule.phase
  · simp only [GroupSchedule.State.outsideOpened, phase, reduceCtorEq, ite_false, add_zero] at partners ⊢
    omega
  · have active := List.length_pos_iff.mpr (a.run.outside_nonempty phase)
    simp only [GroupSchedule.State.outsideOpened, phase, ite_true] at partners ⊢
    omega

theorem FFMethod.quarterMinus_opened_top_weight {ε : ℝ} (a : FFMethod ε .quarterMinus)
    (hε : Admissible ε) : a.state.opened ≤ a.itemWeight (topWeight ε) := by
  have point (i : Fin a.state.opened) : 1 ≤
      ((a.state.own ⟨i.val, i.isLt.trans_le a.run.shape.1⟩).map (topWeight ε)).sum := by
    have nonempty := List.length_pos_iff.mpr (a.run.shape.2.2.1 ⟨i.val, i.isLt.trans_le a.run.shape.1⟩ i.isLt)
    have weight := list_weight_mul_length (topWeight ε) (a.state.own ⟨i.val, i.isLt.trans_le a.run.shape.1⟩) 1 (fun x member => by
      apply Starting.topWeight_positive
      have bound := a.conditions.2.2.2.2 _ x member
      linarith [hε.1])
    omega
  simpa only [FFMethod.itemWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)

theorem FFMethod.easy_opened_top_weight {ε : ℝ} (a : FFMethod ε .easy)
    (hε : Admissible ε) : 4 * a.state.opened ≤ a.itemWeight (topWeight ε) + 2 := by
  have previous := a.run.previous_count (by decide : 1 ≤ FFKind.easy.keep) (fun _ => 2)
    (by intro i; rw [a.conditions.1]; linarith [hε.1])
    (by intro i; rw [a.conditions.1]; norm_num only [Nat.cast_ofNat]; linarith [a.conditions.2.1 i])
  have point (i : Fin a.state.opened) : 4 ≤
      ((a.state.own ⟨i.val, i.isLt.trans_le a.run.shape.1⟩).map (topWeight ε)).sum +
      if i.val + 1 = a.state.opened then 2 else 0 := by
    have weight := list_weight_mul_length (topWeight ε) (a.state.own ⟨i.val, i.isLt.trans_le a.run.shape.1⟩) 2 (fun x member => by
      apply Starting.topWeight_above_nice hε
      have bound := a.conditions.2.2 _ x member
      linarith [hε.1])
    by_cases last : i.val + 1 = a.state.opened
    · have nonempty := List.length_pos_iff.mpr (a.run.shape.2.2.1 ⟨i.val, i.isLt.trans_le a.run.shape.1⟩ i.isLt)
      simp only [last, ite_true]; omega
    · have count := previous ⟨i.val, i.isLt.trans_le a.run.shape.1⟩ (by change i.val + 1 < a.state.opened; have bound := i.isLt; omega)
      simp only [last, ite_false, add_zero]; omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  have error : (∑ i : Fin a.state.opened, if i.val + 1 = a.state.opened then (2 : ℕ) else 0) ≤ 2 := by
    by_cases empty : a.state.opened = 0
    · simp [empty]
    · let last : Fin a.state.opened := ⟨a.state.opened - 1, by omega⟩
      have same (i : Fin a.state.opened) : i.val + 1 = a.state.opened ↔ i = last := by
        constructor
        · intro bound; apply Fin.ext; dsimp [last]; omega
        · intro bound; subst i; dsimp [last]; omega
      simp only [same, Finset.sum_ite_eq', Finset.mem_univ, ite_true, le_refl]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at total
  change 4 * a.state.opened ≤ (∑ i : Fin a.state.opened,
    ((a.state.own ⟨i.val, i.isLt.trans_le a.run.shape.1⟩).map (topWeight ε)).sum) + 2
  omega

end RuleOne
end BinStretching
