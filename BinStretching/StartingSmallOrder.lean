module

public import BinStretching.StartingSmallPostprocess

/-! # First-use order and rejection witnesses for small-item insertions -/

@[expose] public section

namespace BinStretching.Starting

theorem Used.small_member {m : ℕ} {s : State m} (used : Used s) (b : Fin m) (small : (s.tag b).smallBin = true) :
    b ∈ s.order := by
  apply (used b).mpr
  rcases Tag.smallBin_cases small with tag | tag <;> simp [tag]

theorem recordFirstUse_idx {m : ℕ} (order : List (Fin m)) (b i : Fin m) (member : i ∈ order) :
    (recordFirstUse order b).idxOf i = order.idxOf i := by
  unfold recordFirstUse
  split_ifs
  · rfl
  · exact List.idxOf_append_of_mem member

theorem recordFirstUse_new_idx {m : ℕ} (order : List (Fin m)) (b : Fin m) (absent : b ∉ order) :
    (recordFirstUse order b).idxOf b = order.length := by
  simp [recordFirstUse, absent, List.idxOf_append_of_notMem]

theorem firstAccept_reject_before {α : Type*} [DecidableEq α] (accept : α → Prop) (order : List α) (b : α)
    (found : firstAccept accept order = some b) (a : α) (earlier : order.idxOf a < order.idxOf b) : ¬accept a := by
  obtain ⟨accepted, front, back, eq, rejects⟩ := firstAccept_some accept order b found
  have absent : b ∉ front := fun member => rejects b member accepted
  rw [eq] at earlier
  have bound : (front ++ b :: back).idxOf b = front.length := by
    rw [List.idxOf_append_of_notMem absent]
    simp
  rw [bound] at earlier
  have member : a ∈ front := by
    by_contra absent
    rw [List.idxOf_append_of_notMem absent] at earlier
    omega
  exact rejects a member

theorem runQuery_first_reject {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (query : Query m)
    (choice : Choice m) (first : query.best = false) (found : runQuery ε s x query = some choice)
    (b : Fin m) (earlier : (allBins s).idxOf b < (allBins s).idxOf choice.bin) : ¬accepted ε s x query b := by
  unfold runQuery at found
  rw [first] at found
  simp only [Bool.false_eq_true, ite_false] at found
  cases search : firstAccept (accepted ε s x query) (allBins s) with
  | none => simp [search] at found
  | some a =>
    simp only [search, Option.map_some, Option.some.injEq] at found
    subst choice
    exact firstAccept_reject_before _ _ a search b earlier

theorem small_rejection_of_not_accepted {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε) (b : Fin m) (small : (s.tag b).smallBin = true)
    (rejected : ¬accepted ε s x ⟨.smallExisting, false,
      fun b => (s.tag b = .small ∨ s.tag b = .halfSmall) ∧ (smallPart ε (s.virtual b)).sum + x ≤ 6 - 6 * ε,
      fun b => if s.tag b = .halfSmall then .halfSmall else .small⟩ b) :
    6 - 6 * ε < (smallPart ε (s.virtual b)).sum + x := by
  by_contra no
  have slot := le_of_not_gt no
  have fits := ready.small_fits hε b small slot
  apply rejected
  rcases Tag.smallBin_cases small with tag | tag <;> simp [accepted, tag, slot, fits]

theorem smallExisting_rejects_before {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (used : Used s) (hε : Admissible ε) (choice : Choice m)
    (found : runQuery ε s x ⟨.smallExisting, false,
      fun b => (s.tag b = .small ∨ s.tag b = .halfSmall) ∧ (smallPart ε (s.virtual b)).sum + x ≤ 6 - 6 * ε,
      fun b => if s.tag b = .halfSmall then .halfSmall else .small⟩ = some choice)
    (b : Fin m) (small : (s.tag b).smallBin = true) (earlier : s.order.idxOf b < s.order.idxOf choice.bin) :
    6 - 6 * ε < (smallPart ε (s.virtual b)).sum + x := by
  have spec := runQuery_spec ε s x _ choice found
  have chosen : (s.tag choice.bin).smallBin = true := by
    rcases spec.2.1.1 with tag | tag <;> simp [tag, Tag.smallBin]
  apply small_rejection_of_not_accepted ready hε b small
  apply runQuery_first_reject ε s x _ choice rfl found b
  simpa only [allBins, List.idxOf_append_of_mem (used.small_member b small),
    List.idxOf_append_of_mem (used.small_member choice.bin chosen)] using earlier

theorem smallExisting_none_rejects {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (ready : Ready ε xs s)
    (hε : Admissible ε)
    (failed : runQuery ε s x ⟨.smallExisting, false,
      fun b => (s.tag b = .small ∨ s.tag b = .halfSmall) ∧ (smallPart ε (s.virtual b)).sum + x ≤ 6 - 6 * ε,
      fun b => if s.tag b = .halfSmall then .halfSmall else .small⟩ = none)
    (b : Fin m) (small : (s.tag b).smallBin = true) :
    6 - 6 * ε < (smallPart ε (s.virtual b)).sum + x :=
  small_rejection_of_not_accepted ready hε b small ((runQuery_none ε s x _).mp failed b)

end BinStretching.Starting
