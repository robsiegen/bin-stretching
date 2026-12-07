module

public import BinStretching.RuleOneFirstFitOpening

/-!
# First Fit supplies its outside closure certificates

The outside cases are easy bins and the fourth bin of a quarter-minus
group. Rejection of the successor derives the item count, and the method
trace records the size range. The additional condition only identifies
which position in a quarter-minus group is outside.
-/

@[expose] public section

namespace BinStretching.RuleOne

def FFOutsideConditions {ε : ℝ} {kind : FFKind} (a : FFMethod ε kind) (i : Fin a.n) : Prop :=
  match kind with
  | .easy => True
  | .quarterMinus => i.val % 4 = 3
  | _ => False

theorem FFMethod.outside_certificate {ε : ℝ} {kind : FFKind} (a : FFMethod ε kind)
    (hε : Admissible ε) (i : Fin a.n) (closed : i.val + 1 < a.state.opened)
    (conditions : FFOutsideConditions a i) : OutsideCertificate ε (a.state.bins i) := by
  have sublist := (a.run.mixed.invariants a.capacity_nonneg).2.2.1 i
  cases kind with
  | firstSmall => exact False.elim conditions
  | secondSmall => exact False.elim conditions
  | quarter => exact False.elim conditions
  | large => exact False.elim conditions
  | easy =>
    have count := a.run.previous_count (by decide) (fun _ => 2)
      (by intro j; rw [a.conditions.1]; dsimp; linarith [hε.1])
      (by intro j; rw [a.conditions.1]; dsimp; nlinarith [a.conditions.2.1 j]) i closed
    exact OutsideCertificate.easy (a.state.own i) sublist count (a.conditions.2.2 i)
  | quarterMinus =>
    have count := a.run.previous_count (by decide) (fun j => if j.val % 4 = 3 then 3 else 0)
      a.conditions.1 (by
        intro j
        split_ifs with hj
        · simpa using a.conditions.2.2.2.1 j hj
        · simpa using a.capacity_nonneg j) i closed
    have position : i.val % 4 = 3 := conditions
    have count' : 3 ≤ (a.state.own i).length := by simpa [position] using count
    exact OutsideCertificate.quarterMinus (a.state.own i) sublist count' (a.conditions.2.2.2.2 i)

namespace Controller

theorem FFOpening.certified_step_from_items {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    {s : State m ε ignored} {kind : FFKind} (a : FFOpening initial capacity ignored s kind)
    (h : CertifiedRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε)
    (conditions : ∀ i : Fin (a.method.state.opened - kind.keep),
      a.binding.closureAddress i ∈ s.base.table.active kind.tableKind →
      a.binding.closureAddress i ∉ s.base.physical.pool.special →
        FFOutsideConditions a.method ⟨i.val, i.isLt.trans_le ((Nat.sub_le _ _).trans a.method.run.shape.1)⟩)
    (pool : BinPool.State m)
    (batch : BinPool.RemovalBatch (s.base.table.active kind.tableKind \ a.binding.active)
      (BinPool.touch s.base.physical.pool a.bin) pool) :
    CertifiedRun initial capacity ignored initialΦ ε unused special sources (a.x :: xs) (a.state pool) := by
  refine CertifiedRun.next h (a.step pool batch) ?_
  intro b hb hn
  change b ∈ pool.closedOutside \ s.base.physical.pool.closedOutside at hb
  rw [batch.outside] at hb
  have hm := Finset.mem_sdiff.mp hb
  rcases Finset.mem_union.mp hm.1 with old | new
  · exact False.elim (hm.2 old)
  · have hc := Finset.mem_sdiff.mp new
    obtain ⟨i, _, he⟩ := Finset.mem_map.mp (a.active_properties.2.2 hc.1)
    subst b
    have hi : i.val + 1 < a.method.state.opened := by
      have := i.isLt
      have := kind.keep_pos
      omega
    have certificate := a.method.outside_certificate hε
      ⟨i.val, i.isLt.trans_le ((Nat.sub_le _ _).trans a.method.run.shape.1)⟩ hi
      (conditions i (Finset.mem_sdiff.mp hc.1).1 hc.2)
    exact certificate.mono (a.binding.contents ⟨i.val, i.isLt.trans_le (Nat.sub_le _ _)⟩)


end Controller
end BinStretching.RuleOne
