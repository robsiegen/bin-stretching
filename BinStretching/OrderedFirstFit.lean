module

public import BinStretching.MixedFirstFit
public import BinStretching.FillUpPrefixes

/-!
# First Fit with opening order and closed-bin insertions

Bins have permanent positions in order of first use. A tracked item either
uses an opened bin or opens the next position. Other types may insert into
closed bins only. Consequently the last open bin contains only its own
items when its successor opens. The item counts needed by the volume
lemmas are proved from that rejection, not assumed as closure certificates.

The upper bound is allowed to decrease over time: an item at position j
must obey the bounds fixed for positions at most j. This includes inherited
quarter-minus bins across the stage changes.
-/

@[expose] public section

namespace BinStretching.OrderedFirstFit

open scoped BigOperators

structure State (m : ℕ) where
  opened : ℕ
  bins : Fin m → List ℝ
  own : Fin m → List ℝ

def initial (m : ℕ) : State m := ⟨0, fun _ => [], fun _ => []⟩

def put {m : ℕ} (s : State m) (j : Fin m) (x : ℝ) (opened : ℕ) : State m :=
  ⟨opened, Function.update s.bins j (x :: s.bins j),
    Function.update s.own j (x :: s.own j)⟩

inductive Run {m : ℕ} (keep : ℕ) (capacity upper : Fin m → ℝ) : State m → Prop
  | empty : Run keep capacity upper (initial m)
  | pack {s} (previous : Run keep capacity upper s) (j : Fin m) (x : ℝ)
      (opened : j.val < s.opened) (nonneg : 0 ≤ x)
      (size : ∀ i, i ≤ j → x ≤ upper i)
      (fits : (s.bins j).sum + x ≤ capacity j)
      (first : ∀ i, i < j → capacity i < (s.bins i).sum + x) :
      Run keep capacity upper (put s j x s.opened)
  | openBin {s} (previous : Run keep capacity upper s) (j : Fin m) (x : ℝ)
      (next : j.val = s.opened) (nonneg : 0 ≤ x)
      (size : ∀ i, i ≤ j → x ≤ upper i)
      (fits : (s.bins j).sum + x ≤ capacity j)
      (first : ∀ i, i < j → capacity i < (s.bins i).sum + x) :
      Run keep capacity upper (put s j x (s.opened + 1))
  | extra {s} (previous : Run keep capacity upper s) (j : Fin m) (x : ℝ)
      (closed : j.val + keep < s.opened) (nonneg : 0 ≤ x)
      (fits : (s.bins j).sum + x ≤ capacity j) :
      Run keep capacity upper
        ⟨s.opened, Function.update s.bins j (x :: s.bins j), s.own⟩

theorem Run.mixed {m keep : ℕ} {capacity upper : Fin m → ℝ} {s : State m}
    (h : Run keep capacity upper s) : MixedFirstFit capacity s.bins s.own := by
  induction h with
  | empty => exact MixedFirstFit.empty
  | pack _ j x _ hx _ hf hr ih => exact MixedFirstFit.tracked ih j x hx hf hr
  | openBin _ j x _ hx _ hf hr ih => exact MixedFirstFit.tracked ih j x hx hf hr
  | extra _ j x _ hx hf ih => exact MixedFirstFit.extra ih j x hx hf

theorem Run.shape {m keep : ℕ} {capacity upper : Fin m → ℝ} {s : State m}
    (h : Run keep capacity upper s) :
    s.opened ≤ m ∧
      (∀ i, s.opened ≤ i.val → s.bins i = []) ∧
      (∀ i, i.val < s.opened → s.own i ≠ []) ∧
      (∀ i, s.opened ≤ i.val + keep → s.bins i = s.own i) ∧
      (∀ i, ∀ x ∈ s.own i, x ≤ upper i) := by
  induction h with
  | empty => simp [initial]
  | @pack s previous j x hj hx hs hf hr ih =>
    refine ⟨ih.1, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have he : i ≠ j := by intro he; subst i; dsimp [put] at hi; omega
      simpa [put, Function.update_of_ne he] using ih.2.1 i hi
    · intro i hi
      by_cases he : i = j
      · subst i; simp [put]
      · simpa [put, Function.update_of_ne he] using ih.2.2.1 i hi
    · intro i hi
      by_cases he : i = j
      · subst i; simp [put, ih.2.2.2.1 j hi]
      · simpa [put, Function.update_of_ne he] using ih.2.2.2.1 i hi
    · intro i y hy
      by_cases he : i = j
      · subst i
        simp only [put, Function.update_self, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hs j le_rfl
        · exact ih.2.2.2.2 j y hy
      · exact ih.2.2.2.2 i y (by simpa [put, Function.update_of_ne he] using hy)
  | @openBin s previous j x hj hx hs hf hr ih =>
    refine ⟨by have := j.isLt; dsimp [put]; omega, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have he : i ≠ j := by intro he; subst i; dsimp [put] at hi; omega
      simpa [put, Function.update_of_ne he] using ih.2.1 i (by dsimp [put] at hi; omega)
    · intro i hi
      by_cases he : i = j
      · subst i; simp [put]
      · have hv : i.val ≠ j.val := fun hv => he (Fin.ext hv)
        simpa [put, Function.update_of_ne he] using ih.2.2.1 i (by dsimp [put] at hi; omega)
    · intro i hi
      have hi' : s.opened ≤ i.val + keep := by dsimp [put] at hi; omega
      by_cases he : i = j
      · subst i; simp [put, ih.2.2.2.1 j hi']
      · simpa [put, Function.update_of_ne he] using ih.2.2.2.1 i hi'
    · intro i y hy
      by_cases he : i = j
      · subst i
        simp only [put, Function.update_self, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hs j le_rfl
        · exact ih.2.2.2.2 j y hy
      · exact ih.2.2.2.2 i y (by simpa [put, Function.update_of_ne he] using hy)
  | @extra s previous j x hj hx hf ih =>
    refine ⟨ih.1, ?_, ih.2.2.1, ?_, ih.2.2.2.2⟩
    · intro i hi
      have he : i ≠ j := by intro he; subst i; dsimp at hi; omega
      simpa [Function.update_of_ne he] using ih.2.1 i hi
    · intro i hi
      have he : i ≠ j := by intro he; subst i; dsimp at hi; omega
      simpa [Function.update_of_ne he] using ih.2.2.2.1 i hi

/-- Opening a successor supplies the count in its predecessor. At that
moment the predecessor has no extra items. Previously established counts
survive all subsequent insertions. -/
theorem Run.previous_count {m keep : ℕ} {capacity upper : Fin m → ℝ} {s : State m}
    (h : Run keep capacity upper s) (hk : 1 ≤ keep) (count : Fin m → ℕ)
    (hu : ∀ i, 0 ≤ upper i) (hc : ∀ i, (count i : ℝ) * upper i ≤ capacity i) :
    ∀ i, i.val + 1 < s.opened → count i ≤ (s.own i).length := by
  induction h with
  | empty => simp [initial]
  | @pack s previous j x hj hx hs hf hr ih =>
    intro i hi
    have old := ih i hi
    by_cases he : i = j
    · subst i; simpa [put] using (Nat.le_succ_of_le old)
    · simpa [put, Function.update_of_ne he] using old
  | @openBin s previous j x hj hx hs hf hr ih =>
    intro i hi
    have hij : i < j := by change i.val < j.val; dsimp [put] at hi; omega
    have he : i ≠ j := ne_of_lt hij
    simp only [put, Function.update_of_ne he]
    by_cases hold : i.val + 1 < s.opened
    · exact ih i hold
    have hpure := previous.shape.2.2.2.1 i (by dsimp [put] at hi; omega)
    have reject := hr i hij
    rw [hpure] at reject
    have bound := list_sum_le_length_mul (s.own i) (upper i) (previous.shape.2.2.2.2 i)
    have xbound := hs i (le_of_lt hij)
    by_contra hn
    have hn' : ((s.own i).length : ℝ) + 1 ≤ (count i : ℝ) := by
      exact_mod_cast (show (s.own i).length + 1 ≤ count i by omega)
    have mul := mul_le_mul_of_nonneg_right hn' (hu i)
    nlinarith [hc i]
  | extra previous j x hj hx hf ih => exact ih

end BinStretching.OrderedFirstFit
