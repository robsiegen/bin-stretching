module

public import BinStretching.FillUpReserve

/-!
# Cumulative quota-group order

The hard-item methods first open a special bin, then an outside bin,
then the remaining special bins of the group. Counts record removed
bins; the phase records the one currently open bin. The test against
the cumulative real quota is equivalent to rounding down once per
period, rather than rounding each group separately.

This is the counter component of the controller. Physical availability,
item quotas, and placement capacity are handled separately.
-/

@[expose] public section

namespace BinStretching

namespace GroupSchedule

inductive Phase where
  | special
  | outside
  deriving DecidableEq

structure State where
  special : ℕ
  outside : ℕ
  phase : Phase
  deriving DecidableEq

/-- Finish the current full bin and open its prescribed successor. -/
inductive Step (ρ : ℝ) : State → State → Prop
  | special (d j : ℕ) (h : (d : ℝ) + 1 ≤ ρ * (j : ℝ)) :
      Step ρ ⟨d, j, .special⟩ ⟨d + 1, j, .special⟩
  | toOutside (d j : ℕ) (h : ρ * (j : ℝ) < (d : ℝ) + 1) :
      Step ρ ⟨d, j, .special⟩ ⟨d + 1, j, .outside⟩
  | toSpecial (d j : ℕ) :
      Step ρ ⟨d, j, .outside⟩ ⟨d, j + 1, .special⟩

inductive Reachable (ρ : ℝ) : State → Prop
  | initial : Reachable ρ ⟨0, 0, .special⟩
  | step {s t} : Reachable ρ s → Step ρ s t → Reachable ρ t

/-- While the outside bin is open, exactly one special bin may be
ahead of the cumulative quota. In the other phase there is no excess. -/
def Balanced (ρ : ℝ) (s : State) : Prop :=
  match s.phase with
  | .special => (s.special : ℝ) ≤ ρ * (s.outside : ℝ) ∧
      ρ * (s.outside : ℝ) - ρ < (s.special : ℝ)
  | .outside => ρ * (s.outside : ℝ) < (s.special : ℝ) ∧
      (s.special : ℝ) ≤ ρ * (s.outside : ℝ) + 1

theorem Step.preserves {ρ : ℝ} (hρ : 1 ≤ ρ) {s t : State}
    (h : Step ρ s t) (hb : Balanced ρ s) : Balanced ρ t := by
  cases h with
  | special d j h =>
    change (d : ℝ) ≤ ρ * (j : ℝ) ∧ ρ * (j : ℝ) - ρ < (d : ℝ) at hb
    change ((d + 1 : ℕ) : ℝ) ≤ ρ * (j : ℝ) ∧
      ρ * (j : ℝ) - ρ < ((d + 1 : ℕ) : ℝ)
    push_cast
    exact ⟨h, by linarith [hb.2]⟩
  | toOutside d j h =>
    change (d : ℝ) ≤ ρ * (j : ℝ) ∧ ρ * (j : ℝ) - ρ < (d : ℝ) at hb
    change ρ * (j : ℝ) < ((d + 1 : ℕ) : ℝ) ∧
      ((d + 1 : ℕ) : ℝ) ≤ ρ * (j : ℝ) + 1
    push_cast
    exact ⟨h, by linarith [hb.1]⟩
  | toSpecial d j =>
    change ρ * (j : ℝ) < (d : ℝ) ∧ (d : ℝ) ≤ ρ * (j : ℝ) + 1 at hb
    change (d : ℝ) ≤ ρ * ((j + 1 : ℕ) : ℝ) ∧
      ρ * ((j + 1 : ℕ) : ℝ) - ρ < (d : ℝ)
    push_cast
    constructor <;> nlinarith [hb.1, hb.2]

theorem Reachable.balanced {ρ : ℝ} (hρ : 1 ≤ ρ) {s : State}
    (h : Reachable ρ s) : Balanced ρ s := by
  induction h with
  | initial => simpa [Balanced] using (show 0 < ρ by linarith)
  | step _ hs ih => exact hs.preserves hρ ih

theorem Reachable.discrepancy {ρ : ℝ} (hρ : 1 ≤ ρ) {s : State}
    (h : Reachable ρ s) :
    ρ * (s.outside : ℝ) - ρ < (s.special : ℝ) ∧
      (s.special : ℝ) ≤ ρ * (s.outside : ℝ) + 1 := by
  have hb := h.balanced hρ
  cases he : s.phase with
  | special =>
    simp only [Balanced, he] at hb
    exact ⟨hb.2, by linarith [hb.1]⟩
  | outside =>
    simp only [Balanced, he] at hb
    exact ⟨by linarith [hb.1], hb.2⟩




/-- Full-bin volume and the first item of the open outside bin pay for
all removals at every prefix of this counter execution. -/
theorem Reachable.prefix_volume {ρ : ℝ} (hρ : 1 ≤ ρ) {s : State}
    (h : Reachable ρ s) (target a b current total : ℝ)
    (ha : a ≤ target) (hgroup : (ρ + 1) * target ≤ ρ * a + b)
    (hcurrent : 0 ≤ current)
    (hfirst : s.phase = .outside → target - a ≤ current)
    (htotal : a * (s.special : ℝ) + b * (s.outside : ℝ) + current ≤ total) :
    target * ((s.special : ℝ) + (s.outside : ℝ)) ≤ total := by
  have hb := h.balanced hρ
  have hj : (0 : ℝ) ≤ (s.outside : ℝ) := Nat.cast_nonneg _
  have hsurplus := mul_nonneg (sub_nonneg.mpr hgroup) hj
  cases he : s.phase with
  | special =>
    simp only [Balanced, he] at hb
    have hdeficit := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.1)
    nlinarith
  | outside =>
    simp only [Balanced, he] at hb
    have hdeficit := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb.2)
    have hx := hfirst he
    nlinarith

end GroupSchedule

end BinStretching
