module

public import BinStretching.StartingSmallContents

/-! # A bare half bin excludes bins containing only small or quarter items -/

@[expose] public section

namespace BinStretching.Starting

def Tag.lowStart : Tag → Bool
  | .small | .quarterOne => true
  | _ => false

def BareInvariant {m : ℕ} (s : Partition m) : Prop :=
  tagCount s .halfBare = 0 ∨ count s Tag.lowStart = 0

theorem BareInvariant.update {m : ℕ} {s : Partition m} (before : BareInvariant s)
    (b : Fin m) (tag : Tag) (bare : tag = .halfBare → count s Tag.lowStart = 0)
    (low : tag.lowStart = true → (s b).lowStart = true ∨ tagCount s .halfBare = 0) :
    BareInvariant (Function.update s b tag) := by
  have bares := count_update s (· == Tag.halfBare) b tag
  have lows := count_update s Tag.lowStart b tag
  unfold BareInvariant tagCount at *
  by_cases isBare : tag = .halfBare
  · have zero := bare isBare
    subst tag
    simp only [Tag.lowStart, Bool.false_eq_true, ite_false, Nat.add_zero] at lows
    right; omega
  by_cases isLow : tag.lowStart = true
  · rcases low isLow with old | zero
    · have eq : count (Function.update s b tag) Tag.lowStart = count s Tag.lowStart := by
        simp only [old, isLow, ite_true] at lows; omega
      simp [isBare] at bares
      rcases before with none | none
      · left; omega
      · right; omega
    · simp [isBare] at bares
      left; omega
  · have notLow : tag.lowStart = false := by cases h : tag.lowStart <;> simp_all
    simp [isBare] at bares
    simp only [notLow, Bool.false_eq_true, ite_false, Nat.add_zero] at lows
    rcases before with none | none
    · left; omega
    · right; omega

theorem Ready.half_fits_lowStart {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.half.Range ε x) (b : Fin m) (low : (s.tag b).lowStart = true) :
    s.assigned b + x ≤ 18 - 2 * ε := by
  have upper := ready.upper b
  have contents := ready.contents b
  cases tag : s.tag b <;> simp only [tag, Tag.lowStart] at low
  all_goals try contradiction
  all_goals rw [tag] at contents
  · have bound := contents.2.2
    have above := upper (by simp [tag])
    linarith [size.2, hε.1]
  · have bound := contents.quarterOne_level
    have above := upper (by simp [tag])
    linarith [size.2, bound.2, hε.1]

theorem halfExisting_none {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.half.Range ε x)
    (failed : runQuery ε s x ⟨.halfExisting, true, fun b => s.tag b = .small ∨ s.tag b = .quarterOne,
      fun b => if s.tag b = .quarterOne then .halfQuarter else .halfSmall⟩ = none) : count s.tag Tag.lowStart = 0 := by
  apply (count_zero s.tag Tag.lowStart).mpr
  intro b
  by_contra nonzero
  have low : (s.tag b).lowStart = true := by cases h : (s.tag b).lowStart <;> simp_all
  have fits := ready.half_fits_lowStart hε size b low
  apply (runQuery_none ε s x _).mp failed b
  cases tag : s.tag b <;> simp_all [Tag.lowStart, accepted]

theorem Ready.bare_fits_small {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (size : ItemKind.small.Range ε x) (b : Fin m) (bare : s.tag b = .halfBare) :
    s.assigned b + x ≤ 18 - 2 * ε := by
  have contents := ready.contents b
  rw [bare] at contents
  obtain ⟨h, half, eq⟩ := contents
  have upper := ready.upper b (by simp [bare])
  rw [eq, List.sum_singleton] at upper
  linarith [half.2, size.small_upper hε, hε.2]

theorem Ready.bare_fits_quarter {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (_hε : Admissible ε) (size : ItemKind.quarter.Range ε x) (b : Fin m) (bare : s.tag b = .halfBare) :
    s.assigned b + x ≤ 18 - 2 * ε := by
  have contents := ready.contents b
  rw [bare] at contents
  obtain ⟨h, half, eq⟩ := contents
  have upper := ready.upper b (by simp [bare])
  rw [eq, List.sum_singleton] at upper
  linarith [half.2, size.2]

theorem bare_query_none {m : ℕ} {ε x : ℝ} {s : State m} (rule : Rule) (target : Tag)
    (fits : ∀ b, s.tag b = .halfBare → s.assigned b + x ≤ 18 - 2 * ε)
    (failed : runQuery ε s x ⟨rule, false, fun b => s.tag b = .halfBare, fun _ => target⟩ = none) :
    tagCount s.tag .halfBare = 0 := by
  apply (tagCount_zero_iff s.tag _).mpr
  intro b bare
  exact (runQuery_none ε s x _).mp failed b (by simp [accepted, bare, fits b bare])

end BinStretching.Starting
