module

public import BinStretching.StartingExactBins

/-! # The initial quarter item retained by the quarter-bin certificates -/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

def QuarterOrigin (ε : ℝ) (tag : Tag) (xs : List ℝ) (q : ℝ) : Prop :=
  ItemKind.quarter.Range ε q ∧ match tag with
    | .quarterOne => xs = [q]
    | .quarterBig => ∃ b, ItemKind.big.Range ε b ∧ xs = [b, q]
    | .quarterOneFive => SingleFive ε q xs
    | _ => False

theorem quarter_origin_exists {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (b : Fin m) (single : (s.tag b).q1 = true) : ∃ q, QuarterOrigin ε (s.tag b) (s.virtual b) q := by
  have contents := ready.contents b
  cases tag : s.tag b <;> simp only [tag, Tag.q1] at single
  all_goals try contradiction
  all_goals rw [tag] at contents
  · obtain ⟨q, size, eq⟩ := contents
    exact ⟨q, size, eq⟩
  · obtain ⟨q, y, size, big, eq⟩ := contents
    exact ⟨q, size, y, big, eq⟩
  · exact contents

noncomputable def originalQuarter {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : ℝ :=
  if available : ∃ q, QuarterOrigin ε (s.tag b) (s.virtual b) q then Classical.choose available else 0

theorem originalQuarter_spec {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (b : Fin m) (single : (s.tag b).q1 = true) : QuarterOrigin ε (s.tag b) (s.virtual b) (originalQuarter ε s b) := by
  have available := quarter_origin_exists ready b single
  simp only [originalQuarter, dite_eq_left available]
  exact Classical.choose_spec available

theorem originalQuarter_fits {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (exactBins : ExactBins s) (hε : Admissible ε) (b : Fin m)
    (source : s.tag b = .quarterBig ∨ s.tag b = .quarterOneFive) :
    0 ≤ originalQuarter ε s b + (9 - ε) ∧ originalQuarter ε s b + (9 - ε) ≤ s.assigned b := by
  have single : (s.tag b).q1 = true := by rcases source with tag | tag <;> simp [tag, Tag.q1]
  have origin := originalQuarter_spec ready b single
  have exactBin := exactBins b (by rcases source with tag | tag <;> simp [tag, Tag.exactContents])
  have assigned : s.assigned b = (s.virtual b).sum := exactBin.2.trans exactBin.1.sum_eq
  have positive := origin.1.quarter_positive
  refine ⟨by linarith [hε.2], ?_⟩
  rw [assigned]
  rcases source with tag | tag
  · rw [tag] at origin
    obtain ⟨y, big, eq⟩ := origin.2
    rw [eq]
    simp only [List.sum_cons, List.sum_nil]
    linarith [big.1]
  · rw [tag] at origin
    have bound := origin.2.rest_volume hε
    linarith [hε.1]

theorem originalQuarter_source_unit {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (exactBins : ExactBins s) (hε : Admissible ε) (b : Fin m) (source : s.tag b = .quarterOneFive) :
    1 ≤ s.assigned b - (originalQuarter ε s b + (9 - ε)) := by
  have origin := originalQuarter_spec ready b (by simp [source, Tag.q1])
  rw [source] at origin
  have exactBin := exactBins b (by simp [source, Tag.exactContents])
  rw [exactBin.2, exactBin.1.sum_eq]
  exact origin.2.source_credit hε

end BinStretching.Starting
