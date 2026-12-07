module

public import BinStretching.RuleOnePhysicalFirstFit
public import BinStretching.RuleOneInitialization

/-!
# Stage-1 large bins need no physical First Fit rejection

The paper puts one large item in each newly opened bin. Its accounting
trace can use the comparison capacity 9 - epsilon: one such item fits,
and two do not. This derives the trace's rejection facts without asking
whether the physical bin would accept another large item. Only the weak
sublist binding is needed for this type; other items in its physical bins
can be left out of the accounting trace.
-/

@[expose] public section

namespace BinStretching.RuleOne

def FFMethod.large_initial {ε : ℝ} (hε : Admissible ε) (n : ℕ) : FFMethod ε .large :=
  FFMethod.initial .large n (fun _ => 9 - ε) (fun _ => 9 - ε) (fun _ => 0)
    (fun _ => by linarith [hε.2]) (fun _ => le_rfl)
    ⟨rfl, by simp [OrderedFirstFit.initial]⟩

theorem FFMethod.large_rejects {ε : ℝ} (a : FFMethod ε .large) (hε : Admissible ε)
    (bound : ∀ i, a.capacity i ≤ 9 - ε) (x : ℝ) (lower : 6 + 2 * ε ≤ x)
    (i : Fin a.n) (opened : i.val < a.state.opened) :
    a.capacity i < (a.state.bins i).sum + x := by
  have inv := a.run.mixed.invariants a.capacity_nonneg
  have nonempty := a.run.shape.2.2.1 i opened
  obtain ⟨y, hy⟩ : ∃ y, y ∈ a.state.own i := by
    cases he : a.state.own i with
    | nil => exact False.elim (nonempty he)
    | cons y ys => exact ⟨y, by simp⟩
  have member := (inv.2.2.1 i).subset hy
  have volume := List.single_le_sum (inv.2.1 i) y member
  have size := a.conditions.2 i y hy
  linarith [bound i, hε.1]

namespace Controller

/-- A funded one-item large-bin opening. Physical rejection of earlier
bins is deliberately absent; the smaller comparison capacity supplies
the trace's rejection witnesses. -/
def FFOpening.large_one_item {m : ℕ} {ε initialΦ : ℝ} {initial capacity ignored : Fin m → ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ} {s : State m ε ignored}
    (h : Run initial capacity ignored initialΦ ε unused special sources xs s)
    (hε : Admissible ε)
    (comparison : ∀ i, (s.layout.methods.ff .large).capacity i = 9 - ε)
    (j : Fin (s.layout.methods.ff .large).n) (x : ℝ)
    (next : j.val = (s.layout.methods.ff .large).state.opened)
    (lower : 6 + 2 * ε ≤ x) (upper : x ≤ 9 - ε)
    (bin : Fin m) (unusedNow : bin ∈ s.base.physical.pool.unused)
    (untouched : bin ∉ s.base.physical.pool.touched)
    (specialNow : bin ∈ s.base.physical.pool.special)
    (release : (s.layout.methods.ff .large).released j ≤ ignored bin)
    (within : x ≤ s.base.physical.packing.Φ)
    (fits : initial bin + (s.base.physical.packing.bins bin).sum + x ≤ capacity bin)
    (active : s.base.table.active .large = (s.layout.ffBinding .large).active)
    (enabled : 1 ≤ FillUpStages.activeQuota s.base.table.stage .large)
    (funding : StageOneFunding.State m) (funds : OpeningFunding .large s.funding funding) :
    FFOpening initial capacity ignored s .large where
  j := j
  x := x
  next := next
  nonneg := by linarith [hε.1]
  size := by
    intro i hi
    rw [(s.layout.methods.ff .large).conditions.1]
    exact upper
  lower := lower
  fits := by
    rw [(s.layout.methods.ff .large).run.shape.2.1 j next.symm.le, List.sum_nil, zero_add,
      comparison j]
    exact upper
  first i hi := (s.layout.methods.ff .large).large_rejects hε
    (fun i => (comparison i).le) x lower i (lt_of_lt_of_eq hi next)
  bin := bin
  unused := unusedNow
  untouched := untouched
  fresh := h.fresh_of_untouched bin untouched
  release := release
  within := within
  physicalFits := fits
  active := active
  enabled := enabled
  inside := fun _ => specialNow
  funding := funding
  funds := funds



end Controller
end BinStretching.RuleOne
