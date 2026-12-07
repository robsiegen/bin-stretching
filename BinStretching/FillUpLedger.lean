module

public import BinStretching.VolumeAccounting

/-!
# Conserved volume credit during fill-up

New input reduces the remaining offline budget; releasing ignored volume
reduces the ignored account. Both add the same amount to `V`. This module models
the volume-level credit rules. Physical items and bin-class transitions
are handled by the execution and controller modules.
-/

@[expose] public section

namespace BinStretching

structure FillUpLedger where
  Φ : ℝ
  ignored : ℝ
  V : ℝ

namespace FillUpLedger

inductive Step : FillUpLedger → FillUpLedger → Prop
  | unchanged (s) : Step s s
  | newItem (s) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ s.Φ) :
      Step s { s with Φ := s.Φ - x, V := s.V + x }
  | release (s) (x : ℝ) (nonneg : 0 ≤ x) (within : x ≤ s.ignored) :
      Step s { s with ignored := s.ignored - x, V := s.V + x }

inductive Reachable (initialΦ initialIgnored : ℝ) : FillUpLedger → Prop
  | initial : Reachable initialΦ initialIgnored ⟨initialΦ, initialIgnored, 0⟩
  | next {s t} : Reachable initialΦ initialIgnored s → Step s t →
      Reachable initialΦ initialIgnored t

theorem Step.conserves {s t : FillUpLedger} (h : Step s t) :
    t.Φ + t.ignored + t.V = s.Φ + s.ignored + s.V := by
  cases h <;> dsimp <;> ring


theorem Reachable.balance {initialΦ initialIgnored : ℝ} {s : FillUpLedger}
    (h : Reachable initialΦ initialIgnored s) :
    s.Φ + s.ignored + s.V = initialΦ + initialIgnored := by
  induction h with
  | initial => simp
  | next previous step ih => exact step.conserves.trans ih

theorem Reachable.nonneg {initialΦ initialIgnored : ℝ} {s : FillUpLedger}
    (h : Reachable initialΦ initialIgnored s)
    (hΦ : 0 ≤ initialΦ) (hi : 0 ≤ initialIgnored) :
    0 ≤ s.Φ ∧ 0 ≤ s.ignored ∧ 0 ≤ s.V := by
  induction h with
  | initial => exact ⟨hΦ, hi, le_refl 0⟩
  | next previous step ih =>
    obtain ⟨hΦ', hi', hV'⟩ := ih
    cases step with
    | unchanged => exact ⟨hΦ', hi', hV'⟩
    | newItem x hx hwithin =>
      exact ⟨sub_nonneg.mpr hwithin, hi', add_nonneg hV' hx⟩
    | release x hx hwithin =>
      exact ⟨hΦ', sub_nonneg.mpr hwithin, add_nonneg hV' hx⟩


end FillUpLedger
end BinStretching
