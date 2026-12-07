module

public import BinStretching.RuleOneRouting

/-!
# New First Fit bins from physical decisions and maintained bindings

An untouched physical bin guarantees room in a trace planned for at
least m bins. The execution supplies the exact and active bindings used
to translate physical fit/rejection tests. No new layout or closure
certificate is supplied by the caller.
-/

@[expose] public section

namespace BinStretching.RuleOne.Controller

section

variable {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
  {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}

theorem PhysicalMethodRun.ff_room
    (h : PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources xs s) (hε : Admissible ε)
    (kind : FFKind) (b : Fin m) (untouched : b ∉ s.base.physical.pool.touched)
    (planned : m ≤ (s.layout.methods.ff kind).n) :
    (s.layout.methods.ff kind).state.opened < (s.layout.methods.ff kind).n := by
  have fresh := (h.invariants hε).1.invariants.1.fresh_of_untouched b untouched (.inl kind)
  let address := appendAddress (s.layout.ffBinding kind).address b fresh
  have count := Fintype.card_le_of_injective address address.injective
  simp only [Fintype.card_fin] at count
  omega


end
end BinStretching.RuleOne.Controller
