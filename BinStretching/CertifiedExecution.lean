module

public import BinStretching.FillUpExecution
public import BinStretching.OutsideCertificates

/-!
# Rule 2 from certificates checked when outside bins close

The policy supplies a concrete item certificate only for newly closed
ordinary outside bins. All earlier certificates persist automatically,
including when other item types later use an already removed bin. Forced
stage exceptions are tracked monotonically by the existing stage table.
-/

@[expose] public section

namespace BinStretching

theorem FillUpStages.Step.forcedOutside_mono {ι : Type*} [DecidableEq ι]
    {s t : FillUpStages.State ι} (h : FillUpStages.Step s t) : s.forcedOutside ⊆ t.forcedOutside := by
  cases h with
  | openBin => exact Finset.Subset.refl _
  | stageTwo => exact Finset.Subset.refl _
  | stageThree => exact Finset.subset_union_left
  | stageFour => exact Finset.Subset.refl _

namespace FillUpExecution

theorem Step.forcedOutside_mono {m : ℕ} {initial capacity : Fin m → ℝ} {ε : ℝ}
    {s t : State m} {items : List ℝ} (h : Step initial capacity ε s items t) :
    s.table.forcedOutside ⊆ t.table.forcedOutside := by
  cases h with
  | existing => exact Finset.Subset.refl _
  | openBin => exact Finset.Subset.refl _
  | immediate => exact Finset.Subset.refl _
  | promote => exact Finset.Subset.refl _
  | clear table kinds step active pool batch => exact step.forcedOutside_mono

def Certified {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ i ∈ s.physical.pool.closedOutside, i ∉ s.table.forcedOutside →
    OutsideCertificate ε (s.physical.packing.bins i)

inductive CertifiedRun {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε : ℝ)
    (unused special : Finset (Fin m)) : List ℝ → State m → Prop
  | initial : CertifiedRun initial capacity ignored initialΦ ε unused special []
      (FillUpExecution.initial unused special ignored initialΦ)
  | step {xs items s t}
      (previous : CertifiedRun initial capacity ignored initialΦ ε unused special xs s)
      (next : Step initial capacity ε s items t)
      (newly : ∀ i ∈ t.physical.pool.closedOutside \ s.physical.pool.closedOutside,
        i ∉ t.table.forcedOutside → OutsideCertificate ε (t.physical.packing.bins i)) :
      CertifiedRun initial capacity ignored initialΦ ε unused special (items ++ xs) t

end FillUpExecution
end BinStretching
