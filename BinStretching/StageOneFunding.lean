module

public import BinStretching.FillUpLedger
public import Mathlib.Data.Finset.Card

/-!
# Stage 1's one-use source credits

Each source is spent once. A quarter bin consumes one source; a large bin
consumes three. When fewer than three remain, the unfinished large funding
attempt assigns those last credits without opening a bin. Consequently
the large-bin count is exactly the floor of one third of its credit count.
This source bookkeeping is separate from physical item insertion.
-/

@[expose] public section

namespace BinStretching.StageOneFunding

structure State (m : ℕ) where
  available : Finset (Fin m)
  spent : Finset (Fin m)
  quarterBins : ℕ
  largeBins : ℕ
  tailCredits : ℕ
  finished : Bool

def initial {m : ℕ} (sources : Finset (Fin m)) : State m := ⟨sources, ∅, 0, 0, 0, false⟩

def quarter {m : ℕ} (s : State m) (b : Fin m) : State m :=
  {s with available := s.available.erase b, spent := insert b s.spent, quarterBins := s.quarterBins + 1}

def large {m : ℕ} (s : State m) (sources : Finset (Fin m)) : State m :=
  {s with available := s.available \ sources, spent := s.spent ∪ sources, largeBins := s.largeBins + 1}

def finish {m : ℕ} (s : State m) : State m :=
  {s with available := ∅, spent := s.spent ∪ s.available, tailCredits := s.available.card, finished := true}

inductive Step {m : ℕ} : State m → State m → Prop
  | quarter (s : State m) (running : s.finished = false) (b : Fin m) (available : b ∈ s.available) :
      Step s (quarter s b)
  | large (s : State m) (running : s.finished = false) (sources : Finset (Fin m))
      (available : sources ⊆ s.available) (count : sources.card = 3) : Step s (large s sources)
  | finish (s : State m) (running : s.finished = false) (short : s.available.card < 3) : Step s (finish s)

inductive Reachable {m : ℕ} (sources : Finset (Fin m)) : State m → Prop
  | initial : Reachable sources (initial sources)
  | step {s t} : Reachable sources s → Step s t → Reachable sources t

def Valid {m : ℕ} (sources : Finset (Fin m)) (s : State m) : Prop :=
  Disjoint s.available s.spent ∧ s.available ∪ s.spent = sources ∧
    s.spent.card = s.quarterBins + 3 * s.largeBins + s.tailCredits ∧
    s.tailCredits < 3 ∧ (s.finished = false → s.tailCredits = 0)

theorem Step.valid {m : ℕ} {sources : Finset (Fin m)} {s t : State m}
    (h : Step s t) (hv : Valid sources s) : Valid sources t := by
  rcases hv with ⟨hd, hu, hc, ht, hr⟩
  cases h with
  | quarter running b available =>
    have hn : b ∉ s.spent := fun hb => Finset.disjoint_left.mp hd available hb
    refine ⟨?_, ?_, ?_, ht, hr⟩
    · apply Finset.disjoint_left.mpr
      intro i hi hs
      have hm := Finset.mem_erase.mp hi
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hm.1 rfl
      · exact Finset.disjoint_left.mp hd hm.2 hs
    · change s.available.erase b ∪ insert b s.spent = sources
      rw [← hu]
      ext i
      by_cases he : i = b
      · subst i; simp [available]
      · simp [he]
    · change (insert b s.spent).card = s.quarterBins + 1 + 3 * s.largeBins + s.tailCredits
      rw [Finset.card_insert_of_notMem hn, hc]
      omega
  | large running selected available count =>
    have hds : Disjoint s.spent selected := hd.symm.mono_right available
    refine ⟨?_, ?_, ?_, ht, hr⟩
    · apply Finset.disjoint_left.mpr
      intro i hi hs
      have hm := Finset.mem_sdiff.mp hi
      rcases Finset.mem_union.mp hs with old | new
      · exact Finset.disjoint_left.mp hd hm.1 old
      · exact hm.2 new
    · change (s.available \ selected) ∪ (s.spent ∪ selected) = sources
      rw [← hu]
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff]
      have hsub : i ∈ selected → i ∈ s.available := fun hi => available hi
      tauto
    · change (s.spent ∪ selected).card = s.quarterBins + 3 * (s.largeBins + 1) + s.tailCredits
      rw [Finset.card_union_of_disjoint hds, count, hc]
      omega
  | finish running short =>
    have hz := hr running
    refine ⟨by simp [StageOneFunding.finish], ?_, ?_, short, ?_⟩
    · simpa only [StageOneFunding.finish, Finset.empty_union, Finset.union_comm] using hu
    · change (s.spent ∪ s.available).card = s.quarterBins + 3 * s.largeBins + s.available.card
      rw [Finset.card_union_of_disjoint hd.symm, hc, hz]
      omega
    · simp [StageOneFunding.finish]

theorem Reachable.valid {m : ℕ} {sources : Finset (Fin m)} {s : State m}
    (h : Reachable sources s) : Valid sources s := by
  induction h with
  | initial => simp [Valid, StageOneFunding.initial]
  | step previous step ih => exact step.valid ih

theorem Reachable.counts {m : ℕ} {sources : Finset (Fin m)} {s : State m}
    (h : Reachable sources s) :
    s.available.card + s.quarterBins + 3 * s.largeBins + s.tailCredits = sources.card ∧
      (3 * s.largeBins + s.tailCredits) / 3 = s.largeBins := by
  have hv := h.valid
  have he := Finset.card_union_of_disjoint hv.1
  rw [hv.2.1, hv.2.2.1] at he
  have ht := hv.2.2.2.1
  constructor <;> omega

theorem Reachable.spent_subset {m : ℕ} {sources : Finset (Fin m)} {s : State m}
    (h : Reachable sources s) : s.spent ⊆ sources := by
  intro i hi
  rw [← h.valid.2.1]
  exact Finset.mem_union_right _ hi

theorem Reachable.all_assigned {m : ℕ} {sources : Finset (Fin m)} {s : State m}
    (h : Reachable sources s) (done : s.finished = true) : s.available = ∅ ∧ s.spent = sources := by
  cases h with
  | initial => cases done
  | step previous step =>
    cases step with
    | quarter running => simp_all [StageOneFunding.quarter]
    | large running => simp_all [StageOneFunding.large]
    | finish running short =>
      exact ⟨rfl, by simpa only [StageOneFunding.finish, Finset.union_comm] using previous.valid.2.1⟩

end BinStretching.StageOneFunding
