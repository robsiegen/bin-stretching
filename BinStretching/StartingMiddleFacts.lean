module

public import BinStretching.StartingRoutingFacts

/-! # Half and large arrivals eliminate an existing bin of their class -/

@[expose] public section

namespace BinStretching.Starting

theorem Tag.half_cases {tag : Tag} (half : tag.half = true) :
    tag = .halfBare ∨ tag = .halfSmall ∨ tag = .halfQuarter := by
  cases tag <;> simp_all [Tag.half]

theorem Ready.half_pair {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.half.Range ε x) (b : Fin m) (half : (s.tag b).half = true) :
    LargeComplete ε (x :: s.virtual b) ∧ s.assigned b + x ≤ 18 - 2 * ε := by
  have contents := before.contents b
  have active : s.tag b ≠ .frozen := by rcases Tag.half_cases half with eq | eq | eq <;> simp [eq]
  have upper := before.upper b active
  rcases Tag.half_cases half with eq | eq | eq
  · rw [eq] at contents
    obtain ⟨h, hsize, packed⟩ := contents
    rw [packed] at upper ⊢
    simp only [List.sum_singleton] at upper
    exact ⟨two_middle_complete hε size.1 hsize.1 [], by linarith [size.2, hsize.2, hε.2]⟩
  · rw [eq] at contents
    obtain ⟨h, smalls, hsize, small, perm⟩ := contents
    have complete := (two_middle_complete hε size.1 hsize.1 smalls).perm (perm.cons x).symm
    rw [perm.sum_eq, List.sum_cons] at upper
    exact ⟨complete, by linarith [size.2, hsize.2, small.2.2]⟩
  · rw [eq] at contents
    obtain ⟨h, q, hsize, qsize, packed | packed⟩ := contents
    · rw [packed] at upper ⊢
      simp only [List.sum_cons, List.sum_nil] at upper
      exact ⟨two_middle_complete hε size.1 hsize.1 [q], by linarith [size.2, hsize.2, qsize.2, hε.2]⟩
    · rw [packed] at upper ⊢
      simp only [List.sum_cons, List.sum_nil] at upper
      exact ⟨(two_middle_complete hε size.1 hsize.1 [q]).perm (.cons x (.swap q h [])),
        by linarith [size.2, hsize.2, qsize.2, hε.2]⟩

theorem Ready.large_pair {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.large.Range ε x) (b : Fin m) (large : s.tag b = .large) :
    LargeComplete ε (x :: s.virtual b) ∧ s.assigned b + x ≤ 18 - 2 * ε := by
  have contents := before.contents b
  rw [large] at contents
  obtain ⟨y, ysize, packed⟩ := contents
  have upper := before.upper b (by simp [large])
  rw [packed] at upper ⊢
  simp only [List.sum_singleton] at upper
  exact ⟨two_middle_complete hε (by linarith [size.1, hε.1]) (by linarith [ysize.1, hε.1]) [],
    by linarith [size.2, ysize.2]⟩

theorem stepOne_no_half {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.half.Range ε x)
    (failed : runQueries ε s x (stepOneQueries ε s .half x) = none) : count s.tag Tag.half = 0 := by
  apply (count_zero s.tag Tag.half).mpr
  intro b
  by_contra nonzero
  have half : (s.tag b).half = true := by cases h : (s.tag b).half <;> simp_all
  have pair := before.half_pair hε size b half
  have query := (runQueries_none ε s x _).mp failed
    ⟨.bestComplete, true, fun i => canComplete ε s .half x i ∧ ¬(ItemKind.half = .half ∧ s.tag i = .large),
      fun i => completionTarget .half (s.tag i)⟩ (by simp [stepOneQueries])
  have rejects := (runQuery_none ε s x _).mp query b
  apply rejects
  rcases Tag.half_cases half with tag | tag | tag <;>
    simp [accepted, canComplete, tag, niceAllowed, Tag.completeBin, pair.1, pair.2]

theorem stepOne_no_large {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.large.Range ε x)
    (failed : runQueries ε s x (stepOneQueries ε s .large x) = none) : tagCount s.tag .large = 0 := by
  apply (count_zero s.tag (· == Tag.large)).mpr
  intro b
  by_contra nonzero
  have large : s.tag b = .large := by simpa using nonzero
  have pair := before.large_pair hε size b large
  have query := (runQueries_none ε s x _).mp failed
    ⟨.bestComplete, true, fun i => canComplete ε s .large x i ∧ ¬(ItemKind.large = .half ∧ s.tag i = .large),
      fun i => completionTarget .large (s.tag i)⟩ (by simp [stepOneQueries])
  have rejects := (runQuery_none ε s x _).mp query b
  exact rejects (by simp [accepted, canComplete, large, niceAllowed, Tag.completeBin, pair.1, pair.2])

end BinStretching.Starting
