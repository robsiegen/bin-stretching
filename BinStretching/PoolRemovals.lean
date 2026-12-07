module

public import BinStretching.BinPoolHistory

/-!
# Removing prescribed batches of half-full bins

The classification of each removal is read from the current special set.
A finite set of touched unused bins can always be removed in sequence.
The resulting unused and special sets are exactly their set differences
with the batch, while touch status remains unchanged.
-/

@[expose] public section

namespace BinStretching.BinPool

def close {m : ℕ} (s : State m) (b : Fin m) : State m :=
  if b ∈ s.special then removeSpecial s b else removeOutside s b

theorem close_unused {m : ℕ} (s : State m) (b : Fin m) :
    (close s b).unused = s.unused.erase b := by
  unfold close
  split_ifs <;> rfl

theorem close_special {m : ℕ} (s : State m) (b : Fin m) :
    (close s b).special = s.special.erase b := by
  unfold close
  split_ifs with h
  · rfl
  · simp [removeOutside, Finset.erase_eq_of_notMem h]

theorem close_touched {m : ℕ} (s : State m) (b : Fin m) :
    (close s b).touched = s.touched := by
  unfold close
  split_ifs <;> rfl

theorem close_step {m : ℕ} (s : State m) (b : Fin m)
    (hu : b ∈ s.unused) (ht : b ∈ s.touched) : Step s (close s b) := by
  unfold close
  split_ifs with h
  · exact Step.removeSpecial s b hu h ht
  · exact Step.removeOutside s b hu h ht

theorem close_promotions {m : ℕ} (s : State m) (b : Fin m) :
    (close s b).promotions = s.promotions := by
  unfold close
  split_ifs <;> rfl

inductive RemovalBatch {m : ℕ} : Finset (Fin m) → State m → State m → Prop
  | nil (s : State m) : RemovalBatch ∅ s s
  | cons {removed s t} (b : Fin m) (fresh : b ∉ removed)
      (unused : b ∈ s.unused) (touched : b ∈ s.touched)
      (rest : RemovalBatch removed (close s b) t) : RemovalBatch (insert b removed) s t

theorem RemovalBatch.exists {m : ℕ} (removed : Finset (Fin m)) (s : State m)
    (hu : removed ⊆ s.unused) (ht : removed ⊆ s.touched) :
    ∃ t, RemovalBatch removed s t := by
  induction removed using Finset.induction_on generalizing s with
  | empty => exact ⟨s, RemovalBatch.nil s⟩
  | @insert b removed hnot ih =>
    have hbu := hu (Finset.mem_insert_self _ _)
    have hbt := ht (Finset.mem_insert_self _ _)
    have hru : removed ⊆ (close s b).unused := by
      rw [close_unused]
      intro i hi
      exact Finset.mem_erase.mpr ⟨by intro he; subst i; exact hnot hi,
        hu (Finset.mem_insert_of_mem hi)⟩
    have hrt : removed ⊆ (close s b).touched := by
      rw [close_touched]
      exact fun i hi => ht (Finset.mem_insert_of_mem hi)
    obtain ⟨t, hrest⟩ := ih (close s b) hru hrt
    exact ⟨t, RemovalBatch.cons b hnot hbu hbt hrest⟩

theorem RemovalBatch.summary {m : ℕ} {removed : Finset (Fin m)} {s t : State m}
    (h : RemovalBatch removed s t) :
    t.unused = s.unused \ removed ∧ t.special = s.special \ removed ∧ t.touched = s.touched := by
  induction h with
  | nil => simp
  | @cons removed s t b fresh unused touched rest ih =>
    rcases ih with ⟨hu, hd, ht⟩
    refine ⟨?_, ?_, ht.trans (close_touched s b)⟩
    · rw [hu, close_unused]
      ext i
      simp [and_left_comm, and_assoc]
    · rw [hd, close_special]
      ext i
      simp [and_left_comm, and_assoc]

theorem RemovalBatch.steps {m : ℕ} {removed : Finset (Fin m)} {s t : State m}
    (h : RemovalBatch removed s t) : Steps s t := by
  induction h with
  | nil => exact Steps.refl _
  | cons b fresh unused touched rest ih =>
    exact (Steps.next (Steps.refl _) (close_step _ b unused touched)).trans ih

theorem RemovalBatch.promotions {m : ℕ} {removed : Finset (Fin m)} {s t : State m}
    (h : RemovalBatch removed s t) : t.promotions = s.promotions := by
  induction h with
  | nil => rfl
  | cons b fresh unused touched rest ih => exact ih.trans (close_promotions _ b)

end BinStretching.BinPool
