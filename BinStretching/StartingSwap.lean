module

public import BinStretching.StartingReady
public import BinStretching.StartingSwapSelection

/-! # Virtual swaps preserve the physical packing

Only virtual contents, assigned volume and labels change. The new small
bin receives assigned volume 4-4ε and a selected portion of genuine small
items. The other bin is frozen, with assigned volume above 14+2ε.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

structure SwapData {m : ℕ} (ε : ℝ) (s : State m) (a b : Fin m) where
  quarter : ℝ
  big : ℝ
  chosen : List ℝ
  rest : List ℝ
  firstTag : s.tag a = .quarterOne
  secondTag : s.tag b = .complete
  firstContents : s.virtual a = [quarter]
  secondContents : (s.virtual b).Perm (big :: (chosen ++ rest))
  quarterSize : ItemKind.quarter.Range ε quarter
  bigSize : ItemKind.big.Range ε big
  smallContents : SmallContents ε chosen
  smallLower : 4 - 4 * ε ≤ chosen.sum
  rejected : 18 - 2 * ε < s.assigned a + s.assigned b
  zeroWeight : ∀ x ∈ chosen ++ rest, topWeight ε x = 0

theorem SwapData.distinct {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b) : a ≠ b := by
  intro same
  have old := data.firstTag
  rw [same, data.secondTag] at old
  contradiction

noncomputable def swapped {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b) : State m :=
  { s with
    virtual := Function.update (Function.update s.virtual a data.chosen) b (data.big :: data.quarter :: data.rest)
    assigned := Function.update (Function.update s.assigned a (4 - 4 * ε)) b (s.assigned a + s.assigned b - (4 - 4 * ε))
    tag := Function.update (Function.update s.tag a .small) b .frozen }


theorem swapped_frozen_volume {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b) :
    14 + 2 * ε < (swapped data).assigned b := by
  simp only [swapped, Function.update_self]
  linarith [data.rejected]

theorem swapped_items {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} {a b : Fin m}
    (before : ItemInvariant xs s) (data : SwapData ε s a b) : ItemInvariant xs (swapped data) := by
  refine ⟨before.1, ?_⟩
  apply List.Perm.trans ?_ before.2
  apply items_two_bins s.virtual (swapped data).virtual a b data.distinct
  · intro i first second
    simp [swapped, first, second]
  · simp only [swapped, Function.update_self, Function.update_of_ne data.distinct, data.firstContents, List.singleton_append]
    have move : (data.chosen ++ data.big :: data.quarter :: data.rest).Perm
        (data.quarter :: data.big :: (data.chosen ++ data.rest)) :=
      List.perm_middle.trans ((List.perm_middle.cons data.big).trans (.swap _ _ _))
    exact move.trans (data.secondContents.cons data.quarter).symm

theorem swapped_account {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (hε : Admissible ε) (before : AccountInvariant s) (upper : VirtualUpper s) (data : SwapData ε s a b) :
    AccountInvariant (swapped data) := by
  have newPositive : 0 ≤ s.assigned a + s.assigned b - (4 - 4 * ε) := by linarith [data.rejected, hε.1]
  have oldUpper : s.assigned a ≤ data.quarter := by
    have h := upper a (by simp [data.firstTag])
    simpa only [data.firstContents, List.sum_singleton] using h
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases second : i = b
    · subst i; simpa only [swapped, Function.update_self] using newPositive
    by_cases first : i = a
    · subst i; simp only [swapped, Function.update_of_ne second, Function.update_self]; linarith [hε.2]
    · simpa only [swapped, Function.update_of_ne second, Function.update_of_ne first] using before.1 i
  · change (∑ i, Function.update (Function.update s.assigned a (4 - 4 * ε)) b _ i) = _
    rw [sum_update_value, sum_update_value, Function.update_of_ne data.distinct.symm, before.2.1]
    change (∑ i, (s.physical i).sum) - s.assigned a + (4 - 4 * ε) - s.assigned b +
      (s.assigned a + s.assigned b - (4 - 4 * ε)) = ∑ i, (s.physical i).sum
    ring
  · intro i live
    by_cases second : i = b
    · subst i; simp [swapped] at live
    by_cases first : i = a
    · subst i
      have physical := before.2.2 a (by simp [data.firstTag])
      simp only [swapped, Function.update_of_ne second, Function.update_self]
      linarith [data.quarterSize.2]
    · simp only [swapped, Function.update_of_ne second, Function.update_of_ne first] at live ⊢
      exact before.2.2 i live

theorem swapped_upper {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (before : VirtualUpper s) (data : SwapData ε s a b) : VirtualUpper (swapped data) := by
  intro i live
  by_cases second : i = b
  · subst i; simp [swapped] at live
  by_cases first : i = a
  · subst i
    simpa only [swapped, Function.update_of_ne second, Function.update_self] using data.smallLower
  · simp only [swapped, Function.update_of_ne second, Function.update_of_ne first] at live ⊢
    exact before i live

theorem swapped_contents {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (hε : Admissible ε) (before : ContentsInvariant ε s) (data : SwapData ε s a b) :
    ContentsInvariant ε (swapped data) := by
  intro i
  by_cases second : i = b
  · subst i
    simp only [swapped, Function.update_self]
    exact dominant_complete hε data.bigSize.1 (data.quarter :: data.rest)
  by_cases first : i = a
  · subst i
    simpa only [swapped, Function.update_of_ne second, Function.update_self, Contents] using data.smallContents
  · simpa only [swapped, Function.update_of_ne second, Function.update_of_ne first] using before i

theorem Ready.swap {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} {a b : Fin m}
    (before : Ready ε xs s) (hε : Admissible ε) (data : SwapData ε s a b) : Ready ε xs (swapped data) :=
  ⟨before.physicalBounds, swapped_account hε before.account before.upper data, swapped_items before.items data,
    before.order, swapped_contents hε before.contents data, swapped_upper before.upper data⟩

theorem swap_data_exists {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (before : Ready ε xs s) (hε : Admissible ε) (a b : Fin m)
    (first : s.tag a = .quarterOne) (second : s.tag b = .complete)
    (big : ℝ) (smalls : List ℝ) (bigSize : ItemKind.big.Range ε big)
    (source : (s.virtual b).Perm (big :: smalls))
    (zeroWeight : ∀ x ∈ smalls, topWeight ε x = 0)
    (rejected : 18 - 2 * ε < s.assigned a + s.assigned b) : Nonempty (SwapData ε s a b) := by
  have quarterContents := before.contents a
  rw [first] at quarterContents
  obtain ⟨q, quarter, firstContents⟩ := quarterContents
  have firstUpper := before.upper a (by simp [first])
  have secondUpper := before.upper b (by simp [second])
  rw [firstContents, List.sum_singleton] at firstUpper
  rw [source.sum_eq, List.sum_cons] at secondUpper
  have enough : 4 - 4 * ε < smalls.sum := by linarith [quarter.2, bigSize.2]
  have sizes : ∀ x ∈ smalls, 0 ≤ x ∧ x ≤ 3 - 3 * ε := by
    intro x member
    constructor
    · exact before.virtual_nonneg b x (source.mem_iff.mpr (List.mem_cons_of_mem _ member))
    · by_contra tooLarge
      have positive := topWeight_positive (lt_of_not_ge tooLarge)
      rw [zeroWeight x member] at positive
      omega
  obtain ⟨chosen, rest, perm, contents, lower⟩ := swap_portion hε smalls sizes enough
  exact ⟨⟨q, big, chosen, rest, first, second, firstContents, source.trans (perm.cons big),
    quarter, bigSize, contents, lower, rejected, fun x member => zeroWeight x (perm.mem_iff.mpr member)⟩⟩

end BinStretching.Starting
