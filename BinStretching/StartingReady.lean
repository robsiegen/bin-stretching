module

public import BinStretching.StartingDispatchContents
public import BinStretching.StartingItems

/-! # Preserved physical, content and accounting invariants

Quarter balance and exceptional-bin counts are separate invariants. This
structure states the physical meaning of every prescribed placement.
The volume equality is derived from item conservation, rather than stored
again in the physical bounds.
-/

@[expose] public section

namespace BinStretching.Starting

def VirtualUpper {m : ℕ} (s : State m) : Prop :=
  ∀ b, s.tag b ≠ .frozen → s.assigned b ≤ (s.virtual b).sum

structure Ready {m : ℕ} (ε : ℝ) (xs : List ℝ) (s : State m) : Prop where
  physicalBounds : (∀ b x, x ∈ s.physical b → 0 ≤ x) ∧
    (∀ b, (s.physical b).sum ≤ 18 - 2 * ε)
  account : AccountInvariant s
  items : ItemInvariant xs s
  order : OrderInvariant s
  contents : ContentsInvariant ε s
  upper : VirtualUpper s

/-- Item conservation supplies total volume; only nonnegativity and capacity
need a separate physical certificate. -/
theorem Ready.physical {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) : PhysicalInvariant ε xs s :=
  ⟨ready.physicalBounds.1, ready.physicalBounds.2, (items_sum s.physical).symm.trans ready.items.1.sum_eq⟩

theorem initial_ready {ε : ℝ} (hε : Admissible ε) (m : ℕ) : Ready ε [] (initial m) := by
  have physical := initial_physical hε m
  refine ⟨⟨physical.1, physical.2.1⟩, initial_account m, initial_items m, initial_order m, ?_, ?_⟩
  · intro b; rfl
  · intro b _; rfl

theorem put_virtualUpper {m : ℕ} {s : State m} (before : VirtualUpper s)
    (b : Fin m) (x : ℝ) (tag : Tag) (active : s.tag b ≠ .frozen) : VirtualUpper (put s b x tag) := by
  intro i live
  change Function.update s.assigned b (s.assigned b + x) i ≤ (Function.update s.virtual b (x :: s.virtual b) i).sum
  by_cases same : i = b
  · subst i
    simp only [Function.update_self, List.sum_cons]
    linarith [before b active]
  · rw [Function.update_of_ne same, Function.update_of_ne same]
    apply before i
    simpa only [put, Function.update_of_ne same] using live

theorem Ready.insert {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (b : Fin m) (tag : Tag) (active : s.tag b ≠ .frozen) (nonneg : 0 ≤ x)
    (fits : s.assigned b + x ≤ 18 - 2 * ε) (contents : Contents ε tag (x :: s.virtual b)) :
    Ready ε (x :: xs) (put s b x tag) := by
  have physical := put_physical before.physical before.account b x tag active nonneg fits
  exact ⟨⟨physical.1, physical.2.1⟩,
    put_account before.account b x tag active nonneg, put_items before.items b x tag,
    put_order before.order b x tag, put_contents before.contents b tag contents,
    put_virtualUpper before.upper b x tag active⟩

theorem Ready.dispatched {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (nonneg : 0 ≤ x) (choice : Choice m) (selected : dispatch ε s x = some choice) :
    Ready ε (x :: xs) (put s choice.bin x choice.target) := by
  have safe := dispatch_safe ε s x choice selected
  exact before.insert choice.bin choice.target safe.1 nonneg safe.2
    (dispatch_contents hε nonneg before.contents choice selected)

theorem Ready.empty_assigned {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (b : Fin m) (empty : s.tag b = .empty) : s.assigned b = 0 := by
  have contents := before.contents b
  rw [empty] at contents
  change s.virtual b = [] at contents
  have upper := before.upper b (by simp [empty])
  rw [contents, List.sum_nil] at upper
  exact le_antisymm upper (before.account.1 b)

theorem Ready.virtual_nonneg {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (b : Fin m) (x : ℝ) (member : x ∈ s.virtual b) : 0 ≤ x := by
  have virtual : x ∈ Starting.items s.virtual := List.mem_flatMap.mpr ⟨b, by simp, member⟩
  have actual := before.items.1.mem_iff.mpr (before.items.2.mem_iff.mp virtual)
  obtain ⟨a, _, packed⟩ := List.mem_flatMap.mp actual
  exact before.physical.1 a x packed

end BinStretching.Starting
