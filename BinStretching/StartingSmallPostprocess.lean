module

public import BinStretching.StartingBareDispatch

/-! # Small-bin history survives matching, cleanup and swaps -/

@[expose] public section

namespace BinStretching.Starting

theorem CompletionRelabel.bare {a b : Tag} (change : CompletionRelabel a b) :
    (a == Tag.halfBare) = (b == Tag.halfBare) ∧ a.lowStart = b.lowStart := by
  rcases change with rfl | ⟨rfl, rfl | rfl | rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem CompletionRelabel.small {a b : Tag} (change : CompletionRelabel a b) : a.smallBin = b.smallBin := by
  rcases change with rfl | ⟨rfl, rfl | rfl | rfl⟩ <;> rfl

theorem relabel_bare {m : ℕ} {s : State m} (before : BareInvariant s.tag) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) : BareInvariant tags := by
  have bares := count_congr s.tag tags (· == Tag.halfBare) (fun b => (changes b).bare.1)
  have lows := count_congr s.tag tags Tag.lowStart (fun b => (changes b).bare.2)
  simp only [BareInvariant, tagCount] at before ⊢
  simpa only [← bares, ← lows] using before

theorem relabel_used {m : ℕ} {s : State m} (before : Used s) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) : Used (relabel s tags) := by
  intro b
  change b ∈ s.order ↔ tags b ≠ .empty
  rw [before b]
  rcases changes b with eq | ⟨eq, old | old | old⟩ <;> simp_all

theorem relabel_smallRejection {m : ℕ} {ε : ℝ} {s : State m} (before : SmallRejection ε s) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) : SmallRejection ε (relabel s tags) := by
  intro i j first second order x member
  apply before i j ?_ ?_ order x member
  · exact ⟨(changes i).small.trans first.1, first.2⟩
  · exact ⟨(changes j).small.trans second.1, second.2⟩

theorem swapped_bare {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b)
    (before : BareInvariant s.tag) : BareInvariant (swapped data).tag := by
  have bares := swapped_count data (· == Tag.halfBare) rfl rfl
  have lows := swapped_count data Tag.lowStart rfl rfl
  simp only [BareInvariant, tagCount] at before ⊢
  simpa only [bares, lows] using before

theorem swapped_used {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b)
    (before : Used s) : Used (swapped data) := by
  intro i
  change i ∈ s.order ↔ (swapped data).tag i ≠ .empty
  rw [before i]
  by_cases first : i = a
  · subst i; simp [swapped, data.distinct, data.firstTag]
  by_cases second : i = b
  · subst i; simp [swapped, data.secondTag]
  · simp [swapped, first, second]

theorem swapped_lowSmall {m : ℕ} {ε : ℝ} {s : State m} {a b i : Fin m} (data : SwapData ε s a b)
    (low : LowSmall ε (swapped data) i) : i ≠ a ∧ i ≠ b ∧ LowSmall ε s i := by
  have first : i ≠ a := by
    intro eq
    subst i
    have bound := low.2
    simp only [swapped, Function.update_of_ne data.distinct, Function.update_self, data.smallContents.smallPart_eq] at bound
    linarith [data.smallLower]
  have second : i ≠ b := by
    intro eq
    subst i
    simp [LowSmall, swapped, Tag.smallBin] at low
  exact ⟨first, second, by simpa only [LowSmall, swapped, Function.update_of_ne first, Function.update_of_ne second] using low⟩

theorem swapped_smallRejection {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b)
    (before : SmallRejection ε s) : SmallRejection ε (swapped data) := by
  intro i j first second order x member
  obtain ⟨ia, ib, ilow⟩ := swapped_lowSmall data first
  obtain ⟨ja, jb, jlow⟩ := swapped_lowSmall data second
  simp only [swapped, Function.update_of_ne ia, Function.update_of_ne ib, Function.update_of_ne ja, Function.update_of_ne jb] at member ⊢
  exact before i j ilow jlow order x member

theorem postprocess_bare_used_small {m : ℕ} {ε : ℝ} {s : State m}
    (bare : BareInvariant s.tag) (used : Used s) (small : SmallRejection ε s) (choice : Choice m) :
    BareInvariant (postprocess ε s choice).tag ∧ Used (postprocess ε s choice) ∧ SmallRejection ε (postprocess ε s choice) := by
  classical
  unfold postprocess
  split_ifs with existing
  · have changes := (normalizeState_run s).relabels
    exact ⟨relabel_bare bare _ changes, relabel_used used _ changes, relabel_smallRejection small _ changes⟩
  ·
    classical
    have admitted : BareInvariant (admitQuarter s choice.bin).tag ∧ Used (admitQuarter s choice.bin) ∧
        SmallRejection ε (admitQuarter s choice.bin) := by
      unfold admitQuarter
      split_ifs with guard
      · have changes := transfer_relabels s.tag choice.bin guard.1
        exact ⟨relabel_bare bare _ changes, relabel_used used _ changes, relabel_smallRejection small _ changes⟩
      · exact ⟨bare, used, small⟩
    let normalized := normalizeState (admitQuarter s choice.bin)
    have changes := (normalizeState_run (admitQuarter s choice.bin)).relabels
    have cleaned : BareInvariant normalized.tag ∧ Used normalized ∧ SmallRejection ε normalized :=
      ⟨relabel_bare admitted.1 _ changes, relabel_used admitted.2.1 _ changes, relabel_smallRejection admitted.2.2 _ changes⟩
    unfold postprocessNew
    split_ifs
    · unfold finishSwap
      dsimp only
      split_ifs
      · exact ⟨swapped_bare _ cleaned.1, swapped_used _ cleaned.2.1, swapped_smallRejection _ cleaned.2.2⟩
      · exact cleaned
    · exact cleaned

end BinStretching.Starting
