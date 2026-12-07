module

public import BinStretching.StartingInvariant

/-! # Availability of the nice-item priorities -/

@[expose] public section

namespace BinStretching.Starting

def Tag.pendingNice : Tag → Bool
  | .niceOne | .niceTwo => true
  | _ => false

def NiceInvariant {m : ℕ} (s : Partition m) : Prop :=
  count s Tag.pendingNice ≤ 2 ∧ tagCount s .niceTwo ≤ 1

theorem pendingNice_decomposition {m : ℕ} (s : Partition m) :
    count s Tag.pendingNice = tagCount s .niceOne + tagCount s .niceTwo := by
  simp only [tagCount, count, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _; cases s b <;> decide

theorem Ready.nice_fits_one {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.nice.Range ε x) (b : Fin m) (tag : s.tag b = .niceOne) :
    s.assigned b + x ≤ 18 - 2 * ε := by
  have contents := ready.contents b
  rw [tag] at contents
  obtain ⟨y, ysize, packed⟩ := contents
  have upper := ready.upper b (by simp [tag])
  rw [packed] at upper
  simp only [List.sum_singleton] at upper
  linarith [size.2, ysize.2, hε.1]

theorem Ready.nice_fits_two {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.nice.Range ε x) (b : Fin m) (tag : s.tag b = .niceTwo) :
    s.assigned b + x ≤ 18 - 2 * ε := by
  have contents := ready.contents b
  rw [tag] at contents
  obtain ⟨y, z, ysize, zsize, packed⟩ := contents
  have upper := ready.upper b (by simp [tag])
  rw [packed] at upper
  simp only [List.sum_cons, List.sum_nil] at upper
  linarith [size.2, ysize.2, zsize.2, hε.1]

theorem niceTriple_none {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.nice.Range ε x)
    (failed : runQuery ε s x ⟨.niceTriple, false, fun b => s.tag b = .niceTwo, fun _ => .niceThree⟩ = none) :
    tagCount s.tag .niceTwo = 0 := by
  apply (count_zero s.tag (· == Tag.niceTwo)).mpr
  intro b
  by_contra nonzero
  have tag : s.tag b = .niceTwo := by simpa using nonzero
  have fits := ready.nice_fits_two hε size b tag
  exact (runQuery_none ε s x _).mp failed b (by simp [accepted, tag, fits])

theorem nicePair_none {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.nice.Range ε x)
    (failed : runQuery ε s x ⟨.nicePair, false, fun b => tagCount s.tag .niceOne = 2 ∧ s.tag b = .niceOne, fun _ => .niceTwo⟩ = none) :
    tagCount s.tag .niceOne ≠ 2 := by
  intro two
  have positive : 0 < (selected s.tag (· == Tag.niceOne)).card := by
    rw [selected_card]; change 0 < tagCount s.tag .niceOne; omega
  obtain ⟨b, member⟩ := Finset.card_pos.mp positive
  have tag : s.tag b = .niceOne := by simpa [selected] using member
  have fits := ready.nice_fits_one hε size b tag
  exact (runQuery_none ε s x _).mp failed b (by simp [accepted, two, tag, fits])

theorem NiceInvariant.update_noNew {m : ℕ} {s : Partition m} (before : NiceInvariant s)
    (b : Fin m) (tag : Tag) (pending : tag.pendingNice = true → (s b).pendingNice = true)
    (two : tag = .niceTwo → s b = .niceTwo) : NiceInvariant (Function.update s b tag) := by
  exact ⟨(count_update_le s Tag.pendingNice b tag pending).trans before.1,
    (count_update_le s (· == Tag.niceTwo) b tag (by simpa using two)).trans before.2⟩

theorem NiceInvariant.pair {m : ℕ} {s : Partition m} (before : NiceInvariant s)
    (b : Fin m) (tag : s b = .niceOne) (two : tagCount s .niceOne = 2) :
    NiceInvariant (Function.update s b .niceTwo) := by
  have decomposition := pendingNice_decomposition s
  have pending := count_update s Tag.pendingNice b .niceTwo
  have pair := count_update s (· == Tag.niceTwo) b .niceTwo
  simp [tag, Tag.pendingNice] at pending pair
  have bound := before.1
  constructor
  · omega
  · change count (Function.update s b .niceTwo) (· == Tag.niceTwo) ≤ 1
    change count s Tag.pendingNice = tagCount s .niceOne + count s (· == Tag.niceTwo) at decomposition
    omega

theorem NiceInvariant.empty {m : ℕ} {s : Partition m} (before : NiceInvariant s)
    (b : Fin m) (tag : s b = .empty) (noPair : tagCount s .niceTwo = 0) (notTwo : tagCount s .niceOne ≠ 2) :
    NiceInvariant (Function.update s b .niceOne) := by
  have decomposition := pendingNice_decomposition s
  have pending := count_update s Tag.pendingNice b .niceOne
  have pair := count_update s (· == Tag.niceTwo) b .niceOne
  simp [tag, Tag.pendingNice] at pending pair
  have bound := before.1
  constructor
  · omega
  · change count (Function.update s b .niceOne) (· == Tag.niceTwo) ≤ 1
    change count s (· == Tag.niceTwo) = 0 at noPair
    omega

end BinStretching.Starting
