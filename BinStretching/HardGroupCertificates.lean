module

public import BinStretching.OutsideCertificates
public import BinStretching.HardGroupPrefixes

/-! # The quota runs produce certificates for the physical bins they use -/

@[expose] public section

namespace BinStretching

open GroupSchedule

theorem quarterPlus_closed_certificate {ε β : ℝ} (hβ : β ≤ 6 - 6 * ε)
    {xs contents : List ℝ} {s : QuotaGroups.State}
    (h : QuotaGroups.Run 4 quarterPlusQuota ((18 - 2 * ε - β) / 3) xs s)
    (phase : s.schedule.phase = .outside) (full : s.active.length = quarterPlusQuota s.schedule.phase)
    (physical : List.Sublist s.active contents) : OutsideCertificate ε contents := by
  apply OutsideCertificate.quarterPlus β hβ s.active physical
  · simpa only [phase, quarterPlusQuota] using full.ge
  · exact fun x hx => (h.active_items x hx).1

theorem largeMinus_closed_certificate {ε : ℝ} {xs contents : List ℝ} {s : QuotaGroups.State}
    (h : QuotaGroups.Run 1 largeQuota (6 + 2 * ε) xs s)
    (phase : s.schedule.phase = .outside) (full : s.active.length = largeQuota s.schedule.phase)
    (physical : List.Sublist s.active contents) : OutsideCertificate ε contents := by
  apply OutsideCertificate.largeMinus s.active physical
  · simpa only [phase, largeQuota] using full.ge
  · exact fun x hx => (h.active_items x hx).1

theorem largePlus_closed_certificate {ε β : ℝ} (hβ : β ≤ 6 - 6 * ε)
    {xs contents : List ℝ} {s : QuotaGroups.State}
    (h : QuotaGroups.Run ((18 - 2 * ε) / β - 2) largeQuota ((18 - 2 * ε - β) / 2) xs s)
    (phase : s.schedule.phase = .outside) (full : s.active.length = largeQuota s.schedule.phase)
    (physical : List.Sublist s.active contents) : OutsideCertificate ε contents := by
  apply OutsideCertificate.largePlus β hβ s.active physical
  · simpa only [phase, largeQuota] using full.ge
  · exact fun x hx => (h.active_items x hx).1

end BinStretching
