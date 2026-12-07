module

public import BinStretching.StartingEmptyBins
public import Mathlib.Data.Fintype.EquivFin

/-! # Enumerating a selected set of bins in decreasing assigned load -/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def subsetEquiv {m : ℕ} (bins : Finset (Fin m)) : Fin bins.card ≃ bins :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card bins = bins.card)).symm

noncomputable def sortedSubsetEquiv {m : ℕ} (level : Fin m → ℝ) (bins : Finset (Fin m)) : Fin bins.card ≃ bins :=
  (sortedEquiv (fun i => level (subsetEquiv bins i))).trans (subsetEquiv bins)

noncomputable def subsetIndex {m : ℕ} (level : Fin m → ℝ) (bins : Finset (Fin m)) (i : Fin bins.card) : Fin m :=
  sortedSubsetEquiv level bins i

theorem subsetIndex_injective {m : ℕ} (level : Fin m → ℝ) (bins : Finset (Fin m)) :
    Function.Injective (subsetIndex level bins) :=
  Subtype.val_injective.comp (sortedSubsetEquiv level bins).injective

theorem subsetIndex_mem {m : ℕ} (level : Fin m → ℝ) (bins : Finset (Fin m)) (i : Fin bins.card) :
    subsetIndex level bins i ∈ bins := (sortedSubsetEquiv level bins i).property

theorem subsetIndex_surjective {m : ℕ} (level : Fin m → ℝ) (bins : Finset (Fin m))
    (b : Fin m) (member : b ∈ bins) : ∃ i, subsetIndex level bins i = b := by
  obtain ⟨i, eq⟩ := (sortedSubsetEquiv level bins).surjective ⟨b, member⟩
  exact ⟨i, congrArg Subtype.val eq⟩

theorem subsetIndex_decreasing {m : ℕ} (level : Fin m → ℝ) (bins : Finset (Fin m)) :
    Antitone (fun i => level (subsetIndex level bins i)) :=
  sortedEquiv_decreasing (fun i => level (subsetEquiv bins i))

theorem sum_subsetIndex {m : ℕ} (level : Fin m → ℝ) (bins : Finset (Fin m)) (f : Fin m → ℝ) :
    (∑ i, f (subsetIndex level bins i)) = ∑ b ∈ bins, f b := by
  have eq := (sortedSubsetEquiv level bins).sum_comp (fun b : bins => f b)
  simpa only [subsetIndex, Finset.sum_coe_sort] using eq

theorem filter_card_subsetIndex {m : ℕ} (level : Fin m → ℝ) (bins : Finset (Fin m)) (p : Fin m → Prop) :
    (Finset.univ.filter (fun i => p (subsetIndex level bins i))).card = (bins.filter p).card := by
  have image : (Finset.univ.filter (fun i => p (subsetIndex level bins i))).image (subsetIndex level bins) = bins.filter p := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, prop, rfl⟩; exact ⟨subsetIndex_mem level bins i, prop⟩
    · rintro ⟨member, prop⟩
      obtain ⟨i, rfl⟩ := subsetIndex_surjective level bins b member
      exact ⟨i, prop, rfl⟩
  rw [← image, Finset.card_image_iff.mpr (subsetIndex_injective level bins).injOn]

end BinStretching.Starting
