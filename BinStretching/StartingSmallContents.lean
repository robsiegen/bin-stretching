module

public import BinStretching.StartingQuarterBound
public import BinStretching.SmallBins

/-! # The small-item portions of surviving bins -/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

def Tag.smallBin : Tag → Bool
  | .small | .halfSmall => true
  | _ => false

theorem Tag.smallBin_cases {tag : Tag} (small : tag.smallBin = true) : tag = .small ∨ tag = .halfSmall := by
  cases tag <;> simp_all [Tag.smallBin]

theorem SmallContents.perm {ε : ℝ} {xs ys : List ℝ} (contents : SmallContents ε xs) (perm : xs.Perm ys) :
    SmallContents ε ys := by
  refine ⟨?_, fun x member => contents.2.1 x (perm.mem_iff.mpr member), ?_⟩
  · intro empty
    have := perm.length_eq
    rw [empty, List.length_nil] at this
    exact contents.1 (List.length_eq_zero_iff.mp this)
  · rw [← perm.sum_eq]; exact contents.2.2

theorem Contents.smallPart_contents {ε : ℝ} {tag : Tag} {xs : List ℝ} (contents : Contents ε tag xs)
    (hε : Admissible ε) (small : tag.smallBin = true) : SmallContents ε (smallPart ε xs) := by
  rcases Tag.smallBin_cases small with rfl | rfl
  · have old : SmallContents ε xs := contents
    rw [old.smallPart_eq]; exact old
  · obtain ⟨h, smalls, half, small, perm⟩ := contents
    have filtered := perm.filter (fun x => decide (ItemKind.small.Range ε x))
    have eq := small.smallPart_eq
    change List.filter (fun x => decide (ItemKind.small.Range ε x)) smalls = smalls at eq
    have result : (smallPart ε xs).Perm smalls := by
      simpa only [smallPart, List.filter_cons, half_not_small hε half, decide_false, Bool.false_eq_true, ite_false, eq] using filtered
    exact small.perm result.symm

theorem Ready.small_fits {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (b : Fin m) (small : (s.tag b).smallBin = true)
    (slot : (smallPart ε (s.virtual b)).sum + x ≤ 6 - 6 * ε) : s.assigned b + x ≤ 18 - 2 * ε := by
  have contents := ready.contents b
  have active : s.tag b ≠ .frozen := by rcases Tag.smallBin_cases small with tag | tag <;> simp [tag]
  have upper := ready.upper b active
  rcases Tag.smallBin_cases small with tag | tag
  · rw [tag] at contents
    have small : SmallContents ε (s.virtual b) := contents
    rw [small.smallPart_eq] at slot
    linarith [hε.1]
  · rw [tag] at contents
    obtain ⟨h, smalls, half, small, perm⟩ := contents
    rw [Contents.halfSmall_smallPart hε half small perm] at slot
    rw [perm.sum_eq, List.sum_cons] at upper
    linarith [half.2, hε.1]

theorem smallPart_cons_small {ε x : ℝ} (xs : List ℝ) (small : ItemKind.small.Range ε x) :
    smallPart ε (x :: xs) = x :: smallPart ε xs := by simp [smallPart, small]

theorem smallPart_cons_other {ε x : ℝ} (xs : List ℝ) (other : ¬ItemKind.small.Range ε x) :
    smallPart ε (x :: xs) = smallPart ε xs := by simp [smallPart, other]

def LowSmall {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : Prop :=
  (s.tag b).smallBin = true ∧ (smallPart ε (s.virtual b)).sum < 4 - 4 * ε

def SmallRejection {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ i j, LowSmall ε s i → LowSmall ε s j → s.order.idxOf i < s.order.idxOf j →
    ∀ x ∈ smallPart ε (s.virtual j), 6 - 6 * ε < (smallPart ε (s.virtual i)).sum + x

def Used {m : ℕ} (s : State m) : Prop := ∀ b, b ∈ s.order ↔ s.tag b ≠ .empty

theorem initial_used (m : ℕ) : Used (initial m) := by simp [Used, initial]

theorem put_used {m : ℕ} {s : State m} (before : Used s) (b : Fin m) (x : ℝ) (tag : Tag)
    (nonempty : tag ≠ .empty) : Used (put s b x tag) := by
  intro i
  by_cases same : i = b
  · subst i
    simp only [put, Function.update_self, recordFirstUse]
    split_ifs <;> simp_all
  · have old := before i
    simp only [put, Function.update_of_ne same, recordFirstUse]
    split_ifs <;> simp_all

theorem initial_smallRejection (ε : ℝ) (m : ℕ) : SmallRejection ε (initial m) := by
  intro i j low
  simp [LowSmall, initial, Tag.smallBin] at low

end BinStretching.Starting
