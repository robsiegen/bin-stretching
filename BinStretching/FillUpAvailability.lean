module

public import BinStretching.Basic

/-!
# Finite-bin consequences of the fill-up reserves

Here half-full bins are represented by an actual finite set. The numeric
reserves imply the availability of untouched bins, and even of a whole
requested batch of promotions. The selection order is a separate concern.
-/

@[expose] public section

namespace BinStretching

/-- More than fifteen special bins, at most eight half-full, leaves at
least eight untouched special bins. -/
theorem fillUp_untouched_inside {ι : Type*} [DecidableEq ι]
    (D half : Finset ι) (hd : 15 < D.card) (hh : half.card ≤ 8) :
    8 ≤ (D \ half).card := by
  have h := Finset.card_le_card_sdiff_add_card (s := D) (t := half)
  omega

/-- More than 57 unused bins outside the special set leaves at least
fifty untouched bins outside it. -/
theorem fillUp_untouched_outside {ι : Type*} [DecidableEq ι]
    (unused D half : Finset ι) (hd : D.card + 57 < unused.card)
    (hh : half.card ≤ 8) : 50 ≤ ((unused \ D) \ half).card := by
  have h₁ := Finset.card_le_card_sdiff_add_card (s := unused) (t := D)
  have h₂ := Finset.card_le_card_sdiff_add_card (s := unused \ D) (t := half)
  omega


end BinStretching
