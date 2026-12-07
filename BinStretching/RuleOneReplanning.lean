module

public import BinStretching.RuleOneOperationCertificates

/-! # Replanning unused First Fit positions is physically idle -/

@[expose] public section

namespace BinStretching.RuleOne

def FFBinding.replan {m : ℕ} {ε : ℝ} {kind : FFKind} {a : FFMethod ε kind}
    {ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    (binding : FFBinding a.run a.released ignored physical) (p : a.Replan) :
    FFBinding p.method.run p.method.released ignored physical where
  address := binding.address
  contents := binding.contents
  credit i := by
    change p.released ⟨i.val, _⟩ ≤ ignored (binding.address i)
    rw [p.released_fixed _ i.isLt]
    exact binding.credit i

theorem FFBinding.Exact.replan {m : ℕ} {ε : ℝ} {kind : FFKind} {a : FFMethod ε kind}
    {initial capacity ignored : Fin m → ℝ} {physical : CreditedPacking.State m}
    {binding : FFBinding a.run a.released ignored physical}
    (h : binding.Exact initial capacity) (p : a.Replan) :
    (binding.replan p).Exact initial capacity := by
  refine ⟨h.1, ?_⟩
  intro i
  change capacity (binding.address i) - initial (binding.address i) = p.capacity ⟨i.val, _⟩
  rw [p.capacity_fixed _ i.isLt]
  exact h.2 i

def Layout.replanned {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {physical : CreditedPacking.State m} (layout : Layout ε ignored physical)
    (kind : FFKind) (p : (layout.methods.ff kind).Replan) : Layout ε ignored physical :=
  layout.withFF kind p.method ((layout.ffBinding kind).replan p)

@[simp] theorem Layout.replanned_owned {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {physical : CreditedPacking.State m} (layout : Layout ε ignored physical)
    (kind : FFKind) (p : (layout.methods.ff kind).Replan) (k : Family) :
    (layout.replanned kind p).owned k = layout.owned k := by
  rcases k with k | (k | k)
  · cases kind <;> cases k <;> rfl
  · rfl
  · rfl

@[simp] theorem Layout.replanned_closed {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {physical : CreditedPacking.State m} (layout : Layout ε ignored physical)
    (kind : FFKind) (p : (layout.methods.ff kind).Replan) (k : Family) :
    (layout.replanned kind p).closed k = layout.closed k := by
  rcases k with k | (k | k)
  · cases kind <;> cases k <;> rfl
  · rfl
  · rfl

namespace Controller

def State.replanned {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (s : State m ε ignored) (kind : FFKind) (p : (s.layout.methods.ff kind).Replan) :
    State m ε ignored := {s with layout := s.layout.replanned kind p}

theorem State.replan_step {m : ℕ} {ε : ℝ} {initial capacity ignored : Fin m → ℝ}
    (s : State m ε ignored) (kind : FFKind) (p : (s.layout.methods.ff kind).Replan) :
    Step initial capacity ignored ε s [] (s.replanned kind p) where
  physical := Move.idle _
  method := Evolution.replan s.layout.methods kind p
  funding := FundingMove.idle _
  allocation := Allocation.stable (by intro k; simp [State.replanned])
  closed := by intro k; simp [State.replanned]
  removals := by
    intro b hb
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
  quarters := by cases kind <;> rfl
  larges := by cases kind <;> rfl

theorem CertifiedRun.replan {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s)
    (kind : FFKind) (p : (s.layout.methods.ff kind).Replan) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources xs (s.replanned kind p) := by
  exact CertifiedRun.next h (s.replan_step kind p) (by intro b hb; simp [State.replanned] at hb)

theorem QuotaBindings.after_replan {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} (h : QuotaBindings s)
    (kind : FFKind) (p : (s.layout.methods.ff kind).Replan) : QuotaBindings (s.replanned kind p) := by
  intro slot current active
  obtain ⟨k, table, binding⟩ := h slot current active
  refine ⟨k, table, ?_⟩
  exact ⟨binding.owned, binding.unclosed, binding.active, binding.contents, binding.phase⟩

theorem QuarterMinusRoles.after_replan {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    {s : State m ε ignored} (h : QuarterMinusRoles s)
    (kind : FFKind) (p : (s.layout.methods.ff kind).Replan) : QuarterMinusRoles (s.replanned kind p) := by
  cases kind <;> exact h

end Controller
end BinStretching.RuleOne
