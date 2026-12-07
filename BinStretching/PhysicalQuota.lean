module

public import BinStretching.CertifiedExecution
public import BinStretching.PhysicalStages
public import BinStretching.HardGroupCertificates

/-!
# Binding a quota run to its actual current physical bin

The active table names the current bin, its physical contents equal the
quota run's active items, and its special/outside status matches the group
phase. Continuing a bin and advancing to a fresh bin execute both models
together. Capacity is derived from the item upper bound and the quota;
outside closure is supplied by the checked hard-group certificate.
-/

@[expose] public section

namespace BinStretching.FillUpExecution

structure QuotaBinding {m : ℕ} (kind : FillUpStages.Kind) (q : QuotaGroups.State)
    (current : Fin m) (s : State m) : Prop where
  active : s.table.active kind = {current}
  contents : s.physical.packing.bins current = q.active
  phase : current ∈ s.physical.pool.special ↔ q.schedule.phase = .special

end BinStretching.FillUpExecution
