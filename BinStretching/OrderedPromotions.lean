module

public import BinStretching.BinPool

/-!
# Selecting an ordered promotion batch

A batch repeatedly chooses the actual leftmost untouched outside bin.
Enough candidates imply that the entire requested batch exists, with
exact counts and unchanged physical touch status. The same construction
selects the initial ordered special set.
-/

@[expose] public section

namespace BinStretching.BinPool

theorem candidates_promote {m : ℕ} (s : State m) (b : Fin m) :
    candidates (promote s b) = (candidates s).erase b := by
  ext i
  simp [candidates, promote, and_left_comm, and_assoc]

inductive PromotionBatch {m : ℕ} : ℕ → State m → State m → Prop
  | zero (s : State m) : PromotionBatch 0 s s
  | next {n s t} (b : Fin m) (hb : b ∈ candidates s)
      (first : ∀ i ∈ candidates s, b ≤ i)
      (rest : PromotionBatch n (promote s b) t) : PromotionBatch (n + 1) s t

theorem PromotionBatch.exists {m : ℕ} (s : State m) (n : ℕ)
    (hn : n ≤ (candidates s).card) : ∃ t, PromotionBatch n s t := by
  induction n generalizing s with
  | zero => exact ⟨s, PromotionBatch.zero s⟩
  | succ n ih =>
    have hne : (candidates s).Nonempty := Finset.card_pos.mp (by omega)
    let b := (candidates s).min' hne
    have hb : b ∈ candidates s := Finset.min'_mem _ hne
    have hc : n ≤ (candidates (promote s b)).card := by
      rw [candidates_promote, Finset.card_erase_of_mem hb]
      omega
    obtain ⟨t, ht⟩ := ih (promote s b) hc
    exact ⟨t, PromotionBatch.next b hb (fun i hi => Finset.min'_le _ i hi) ht⟩

theorem PromotionBatch.reachable {m : ℕ} {unused special : Finset (Fin m)}
    {n : ℕ} {s t : State m} (h : PromotionBatch n s t)
    (hs : Reachable unused special s) : Reachable unused special t := by
  induction h with
  | zero => exact hs
  | next b hb first rest ih => exact ih (Reachable.step hs (Step.promote _ b hb first))

theorem PromotionBatch.summary {m : ℕ} {n : ℕ} {s t : State m}
    (h : PromotionBatch n s t) :
    t.unused = s.unused ∧ t.touched = s.touched ∧
    t.removedSpecial = s.removedSpecial ∧ t.removedOutside = s.removedOutside ∧
    t.promotions = s.promotions + n ∧ t.special.card = s.special.card + n ∧
    (candidates t).card + n = (candidates s).card := by
  induction h with
  | zero => simp
  | @next n s t b hb first rest ih =>
    have hd := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
    have hc := Finset.card_pos.mpr ⟨b, hb⟩
    simp only [promote, Finset.card_insert_of_notMem hd] at ih
    have hcan : (candidates (promote s b)).card = (candidates s).card - 1 := by
      rw [candidates_promote, Finset.card_erase_of_mem hb]
    rcases ih with ⟨hu, ht, hrd, hro, hp, hds, hcs⟩
    change (candidates t).card + n = (candidates (promote s b)).card at hcs
    rw [hcan] at hcs
    refine ⟨hu, ht, hrd, hro, ?_, ?_, ?_⟩ <;> omega

theorem PromotionBatch.ordered {m : ℕ} {n : ℕ} {s t : State m}
    (h : PromotionBatch n s t) (ho : Ordered s) : Ordered t := by
  induction h with
  | zero => exact ho
  | next b hb first rest ih => exact ih ((Step.promote _ b hb first).ordered ho)

theorem PromotionBatch.closedOutside {m : ℕ} {n : ℕ} {s t : State m}
    (h : PromotionBatch n s t) : t.closedOutside = s.closedOutside := by
  induction h with
  | zero => rfl
  | next b hb first rest ih => exact ih

/-- Choose precisely the leftmost `n` bins, without assuming that an
ordered subset of the requested cardinality already exists. -/
theorem initial_selection {m : ℕ} (unused : Finset (Fin m)) (n : ℕ)
    (hn : n ≤ unused.card) :
    ∃ special : Finset (Fin m), special ⊆ unused ∧ special.card = n ∧
      Ordered (initial unused special) := by
  have hc : candidates (initial unused ∅) = unused := by simp [candidates, initial]
  obtain ⟨t, ht⟩ := PromotionBatch.exists (initial unused ∅) n (by simpa [hc] using hn)
  have hs := ht.summary
  have ho : Ordered (initial unused ∅) := by simp [Ordered, initial]
  have hr := ht.reachable (Reachable.initial (unused := unused) (special := ∅))
  have hi := hr.invariants (Finset.empty_subset _) ho
  refine ⟨t.special, ?_, ?_, ?_⟩
  · simpa only [hs.1, initial] using hi.1
  · simpa [initial] using hs.2.2.2.2.2.1
  · have hot := ht.ordered ho
    simpa only [Ordered, initial, hs.1, hs.2.1] using hot

end BinStretching.BinPool
