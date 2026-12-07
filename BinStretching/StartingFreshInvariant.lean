module

public import BinStretching.StartingFreshRouting

/-! # A newly opened complete bin supplies eight large-weight units when half and dominant arrivals are absent -/

@[expose] public section

namespace BinStretching.Starting

def FreshBin {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : Prop :=
  (s.tag b).fresh = true ∧ ((s.tag b).completeBin = true → 8 ≤ ((s.virtual b).map (largeWeight ε)).sum)

theorem CompletionRelabel.fresh {a b : Tag} (change : CompletionRelabel a b) (old : a.fresh = true) :
    b.fresh = true ∧ (b.completeBin = true → a.completeBin = true) := by
  rcases change with rfl | ⟨rfl, rfl | rfl | rfl⟩ <;> simp_all [Tag.fresh, Tag.completeBin]

theorem finishSwap_fresh_shape {m : ℕ} {ε : ℝ} (s : State m) (a i : Fin m)
    (old : (s.tag i).fresh = true) :
    ((finishSwap ε s a).tag i).fresh = true ∧
      (((finishSwap ε s a).tag i).completeBin = true → (s.tag i).completeBin = true) := by
  unfold finishSwap
  split_ifs with available
  · let data : SwapData ε s a (Classical.choose available) := Classical.choice (Classical.choose_spec available)
    change ((swapped data).tag i).fresh = true ∧ _
    refine ⟨?_, ?_⟩
    · by_cases second : i = Classical.choose available
      · subst i; simp [swapped, Tag.fresh, Tag.completeBin]
      · by_cases first : i = a
        · subst i; simp [data.firstTag, Tag.fresh, Tag.completeBin] at old
        · simpa only [swapped, Function.update_of_ne first, Function.update_of_ne second] using old
    · rw [swapped_complete_bin]; exact id
  · exact ⟨old, id⟩

theorem postprocess_fresh_shape {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) (b : Fin m)
    (old : (s.tag b).fresh = true) :
    ((postprocess ε s choice).tag b).fresh = true ∧
      (((postprocess ε s choice).tag b).completeBin = true → (s.tag b).completeBin = true) := by
  have admitted : ((admitQuarter s choice.bin).tag b).fresh = true ∧
      (((admitQuarter s choice.bin).tag b).completeBin = true → (s.tag b).completeBin = true) := by
    unfold admitQuarter
    split_ifs with guard
    · exact (transfer_relabels s.tag choice.bin guard.1 b).fresh old
    · exact ⟨old, id⟩
  have normalized := ((normalizeState_run (admitQuarter s choice.bin)).relabels b).fresh admitted.1
  unfold postprocess
  split_ifs
  · exact ((normalizeState_run s).relabels b).fresh old
  · unfold postprocessNew
    dsimp only
    split_ifs
    · have swapped := finishSwap_fresh_shape (ε := ε) _ choice.bin b normalized.1
      exact ⟨swapped.1, fun complete => admitted.2 (normalized.2 (swapped.2 complete))⟩
    · exact ⟨normalized.1, fun complete => admitted.2 (normalized.2 complete)⟩

theorem postprocess_freshBin {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (choice : Choice m) (b : Fin m) (old : FreshBin ε s b) :
    FreshBin ε (postprocess ε s choice) b := by
  have tags := postprocess_fresh_shape ε s choice b old.1
  refine ⟨tags.1, ?_⟩
  intro complete
  rw [postprocess_bin_weight hε _ _ (largeWeight ε) (Or.inr rfl)]
  exact old.2 (tags.2 complete)

theorem dispatch_freshBin {m : ℕ} {ε x : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (nonneg : 0 ≤ x)
    (choice : Choice m) (found : dispatch ε s x = some choice)
    (noReset : choice.rule.resetsVolume = false) (notHalf : classify ε x ≠ .half) (notDominant : x ≤ 9 - ε)
    (noSix : ∀ b, (((put s choice.bin x choice.target).virtual b).map (bigWeight ε)).sum < 6)
    (b : Fin m) (old : FreshBin ε s b) : FreshBin ε (put s choice.bin x choice.target) b := by
  by_cases same : b = choice.bin
  · subst b
    have routing := dispatch_fresh_routing choice found noReset notHalf old.1
    refine ⟨by simpa only [put, Function.update_self] using routing.1, ?_⟩
    intro complete
    simp only [put, Function.update_self] at complete ⊢
    rcases routing.2 complete with prior | plain | triple
    · exact weight_sum_insert (old.2 prior) x
    · by_cases prior : (s.tag choice.bin).completeBin = true
      · exact weight_sum_insert (old.2 prior) x
      · have can := (dispatch_new_complete_origin choice found (Bool.eq_false_iff.mpr prior) plain).resolve_right notHalf
        exact canComplete_fresh_large_weight hε contents _ old.1 (Bool.eq_false_iff.mpr prior) notHalf notDominant can
    · have content := dispatch_contents hε nonneg contents choice found
      rw [triple] at content
      have six := content.big_units hε
      change 6 ≤ ((x :: s.virtual choice.bin).map (bigWeight ε)).sum at six
      have below := noSix choice.bin
      simp only [put, Function.update_self] at below
      omega
  · simpa only [FreshBin, put, Function.update_of_ne same] using old


end BinStretching.Starting
