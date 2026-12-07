module

public import BinStretching.StartingSwapWeightFacts

/-! # A big item cannot open a complete bin while a quarter bin is available -/

@[expose] public section

namespace BinStretching.Starting

theorem Ready.big_fits_single {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (size : ItemKind.big.Range ε x)
    (b : Fin m) (single : s.tag b = .quarterOne) : s.assigned b + x ≤ 18 - 2 * ε := by
  have content := ready.contents b
  rw [single] at content
  have level := content.quarterOne_level
  have upper := ready.upper b (by simp [single])
  linarith [size.2, level.1, level.2]

theorem big_single_rejected {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (size : ItemKind.big.Range ε x)
    (failed : runQuery ε s x ⟨.quarterOneComplete, false,
      fun b => s.tag b = .quarterOne ∧ canComplete ε s .big x b,
      fun b => completionTarget .big (s.tag b)⟩ = none) : tagCount s.tag .quarterOne = 0 := by
  apply (count_zero s.tag (· == Tag.quarterOne)).mpr
  intro b
  by_contra nonzero
  have tag : s.tag b = .quarterOne := by simpa using nonzero
  have fits := ready.big_fits_single size b tag
  have complete := dominant_complete hε size.1 (s.virtual b)
  exact (runQuery_none ε s x _).mp failed b
    (by simp [accepted, canComplete, tag, fits, niceAllowed, Tag.completeBin, complete])

theorem stepOne_big_newComplete_noQuarter {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (choice : Choice m)
    (found : runQueries ε s x (stepOneQueries ε s .big x) = some choice)
    (target : choice.target = .complete) (old : (s.tag choice.bin).completeBin = false)
    (size : ItemKind.big.Range ε x) : tagCount s.tag .quarterOne = 0 ∧ tagCount s.tag .quarterTwo = 0 := by
  unfold stepOneQueries at found
  have skipped1 := runQueries_skip _ _ choice found (by
    intro selected
    have out := (runQuery_spec ε s x _ choice selected).2.2.1.symm.trans target
    contradiction)
  have skipped2 := runQueries_skip _ _ choice skipped1.2 (by
    intro selected
    have spec := runQuery_spec ε s x _ choice selected
    have available := spec.2.1
    cases tag : s.tag choice.bin <;> simp_all [Tag.availableComplete, Tag.completeBin])
  have skipped3 := runQueries_skip _ _ choice skipped2.2 (by
    intro selected
    have out := (runQuery_spec ε s x _ choice selected).2.2.1.symm.trans target
    contradiction)
  have skipped4 := runQueries_skip _ _ choice skipped3.2 (by
    intro selected
    have spec := runQuery_spec ε s x _ choice selected
    have single := spec.2.1.1
    have out := spec.2.2.1.symm.trans target
    dsimp only at single out
    simp [single, completionTarget] at out)
  exact ⟨big_single_rejected ready hε size skipped4.1, big_pair_rejected ready hε size skipped3.1⟩

theorem dispatch_big_newComplete_noQuarter {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (choice : Choice m)
    (found : dispatch ε s x = some choice) (kind : classify ε x = .big)
    (target : choice.target = .complete) (old : (s.tag choice.bin).completeBin = false) :
    tagCount s.tag .quarterOne = 0 ∧ tagCount s.tag .quarterTwo = 0 := by
  have size := classify_range ε x
  rw [kind] at size
  unfold dispatch at found
  rw [kind] at found
  simp only [stepTwoQueries, List.append_nil] at found
  exact stepOne_big_newComplete_noQuarter ready hε choice found target old size

end BinStretching.Starting
