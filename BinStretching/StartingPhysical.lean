module

public import BinStretching.StartingContents
public import BinStretching.StartingNormalization
public import BinStretching.CreditedPacking

/-! # Physical packing, virtual contents and assigned volume

Only `put` changes physical contents. Relabeling and virtual reassignment
leave those lists unchanged. A live bin's assigned load upper-bounds its
physical load; frozen bins are excluded from later selections.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators

/-- Raw starting-phase data. A `State` alone need not satisfy the
algorithm's invariants: `Ready` and the higher history certificates supply
those proofs. Capacity in the main theorem concerns `physical`, not the
virtual contents or the assigned accounting loads. -/
structure State (m : ℕ) where
  /-- Actual items in each named bin; old items are never moved. -/
  physical : Fin m → List ℝ
  /-- Contents used in the analysis, which may be virtually reassigned. -/
  virtual : Fin m → List ℝ
  /-- Accounting loads; these bound physical loads on bins still in use. -/
  assigned : Fin m → ℝ
  /-- The current algorithmic class, including empty and frozen bins. -/
  tag : Partition m
  /-- Bins in order of first physical use, recorded without repetitions. -/
  order : List (Fin m)

def initial (m : ℕ) : State m :=
  ⟨fun _ => [], fun _ => [], fun _ => 0, fun _ => .empty, []⟩

def recordFirstUse {m : ℕ} (order : List (Fin m)) (b : Fin m) : List (Fin m) :=
  if b ∈ order then order else order ++ [b]

/-- Insert the current item into one physical bin and update its
virtual/accounting data. The other physical bins are unchanged. This raw
operation accepts arbitrary arguments; the dispatch and invariant lemmas
prove that the selected insertion fits and has the required item type. -/
noncomputable def put {m : ℕ} (s : State m) (b : Fin m) (x : ℝ) (tag : Tag) : State m :=
  ⟨Function.update s.physical b (x :: s.physical b),
    Function.update s.virtual b (x :: s.virtual b),
    Function.update s.assigned b (s.assigned b + x), Function.update s.tag b tag,
    recordFirstUse s.order b⟩

/-- Change algorithmic bin classes only. In particular, changing a
label does not move any physical item. -/
def relabel {m : ℕ} (s : State m) (tags : Partition m) : State m := { s with tag := tags }

def PhysicalInvariant {m : ℕ} (ε : ℝ) (xs : List ℝ) (s : State m) : Prop :=
  (∀ b x, x ∈ s.physical b → 0 ≤ x) ∧
  (∀ b, (s.physical b).sum ≤ 18 - 2 * ε) ∧
  (∑ b, (s.physical b).sum) = xs.sum

def AccountInvariant {m : ℕ} (s : State m) : Prop :=
  (∀ b, 0 ≤ s.assigned b) ∧
  (∑ b, s.assigned b) = ∑ b, (s.physical b).sum ∧
  (∀ b, s.tag b ≠ .frozen → (s.physical b).sum ≤ s.assigned b)

def OrderInvariant {m : ℕ} (s : State m) : Prop :=
  s.order.Nodup ∧ ∀ b, b ∈ s.order ↔ s.physical b ≠ []

theorem sum_update_list {m : ℕ} (bins : Fin m → List ℝ) (b : Fin m) (x : ℝ) :
    (∑ i, (Function.update bins b (x :: bins b) i).sum) = (∑ i, (bins i).sum) + x := by
  have eq : (fun i => (Function.update bins b (x :: bins b) i).sum) =
      Function.update (fun i => (bins i).sum) b (x + (bins b).sum) := by
    funext i
    by_cases same : i = b
    · subst i; simp
    · simp [same]
  rw [eq, sum_update_value]
  ring

theorem initial_physical {ε : ℝ} (hε : Admissible ε) (m : ℕ) : PhysicalInvariant ε [] (initial m) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [initial]
  · intro b; simp only [initial, List.sum_nil]; linarith [hε.2]
  · simp [initial]

theorem initial_account (m : ℕ) : AccountInvariant (initial m) := by simp [AccountInvariant, initial]

theorem initial_order (m : ℕ) : OrderInvariant (initial m) := by simp [OrderInvariant, initial]

theorem put_physical {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (before : PhysicalInvariant ε xs s) (account : AccountInvariant s)
    (b : Fin m) (x : ℝ) (tag : Tag) (active : s.tag b ≠ .frozen)
    (nonneg : 0 ≤ x) (fits : s.assigned b + x ≤ 18 - 2 * ε) :
    PhysicalInvariant ε (x :: xs) (put s b x tag) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i y member
    change y ∈ Function.update s.physical b (x :: s.physical b) i at member
    by_cases same : i = b
    · subst i
      simp only [Function.update_self, List.mem_cons] at member
      rcases member with rfl | old
      · exact nonneg
      · exact before.1 b y old
    · rw [Function.update_of_ne same] at member
      exact before.1 i y member
  · intro i
    change (Function.update s.physical b (x :: s.physical b) i).sum ≤ _
    by_cases same : i = b
    · subst i
      rw [Function.update_self, List.sum_cons]
      linarith [account.2.2 b active]
    · rw [Function.update_of_ne same]
      exact before.2.1 i
  · change (∑ i, (Function.update s.physical b (x :: s.physical b) i).sum) = _
    rw [sum_update_list, before.2.2, List.sum_cons]
    ring

theorem put_account {m : ℕ} {s : State m} (account : AccountInvariant s)
    (b : Fin m) (x : ℝ) (tag : Tag) (active : s.tag b ≠ .frozen) (nonneg : 0 ≤ x) :
    AccountInvariant (put s b x tag) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change 0 ≤ Function.update s.assigned b (s.assigned b + x) i
    by_cases same : i = b
    · subst i; simp only [Function.update_self]; exact add_nonneg (account.1 b) nonneg
    · rw [Function.update_of_ne same]; exact account.1 i
  · change (∑ i, Function.update s.assigned b (s.assigned b + x) i) =
      ∑ i, (Function.update s.physical b (x :: s.physical b) i).sum
    rw [sum_update_value, sum_update_list, account.2.1]
    ring
  · intro i live
    change (Function.update s.physical b (x :: s.physical b) i).sum ≤ Function.update s.assigned b (s.assigned b + x) i
    by_cases same : i = b
    · subst i
      simp only [Function.update_self, List.sum_cons]
      linarith [account.2.2 b active]
    · rw [Function.update_of_ne same, Function.update_of_ne same]
      apply account.2.2 i
      simpa only [put, Function.update_of_ne same] using live

theorem recordFirstUse_nodup {m : ℕ} (order : List (Fin m)) (b : Fin m) (nodup : order.Nodup) :
    (recordFirstUse order b).Nodup := by
  unfold recordFirstUse
  split_ifs with member
  · exact nodup
  · simp [List.nodup_append, nodup]
    intro a ha same
    exact member (same ▸ ha)

theorem recordFirstUse_mem {m : ℕ} (order : List (Fin m)) (b i : Fin m) :
    i ∈ recordFirstUse order b ↔ i ∈ order ∨ i = b := by
  unfold recordFirstUse
  split_ifs with member
  · constructor
    · exact Or.inl
    · rintro (old | rfl) <;> assumption
  · simp

theorem put_order {m : ℕ} {s : State m} (order : OrderInvariant s) (b : Fin m) (x : ℝ) (tag : Tag) :
    OrderInvariant (put s b x tag) := by
  refine ⟨recordFirstUse_nodup s.order b order.1, ?_⟩
  intro i
  change i ∈ recordFirstUse s.order b ↔ Function.update s.physical b (x :: s.physical b) i ≠ []
  rw [recordFirstUse_mem, order.2 i]
  by_cases same : i = b
  · subst i; simp
  · simp [same]


theorem relabel_account {m : ℕ} {s : State m} (before : AccountInvariant s) (tags : Partition m)
    (frozen : ∀ b, s.tag b = .frozen → tags b = .frozen) : AccountInvariant (relabel s tags) := by
  exact ⟨before.1, before.2.1, fun b live => before.2.2 b (fun old => live (frozen b old))⟩

end BinStretching.Starting
