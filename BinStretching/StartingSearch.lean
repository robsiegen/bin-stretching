module

public import BinStretching.StartingPhysical

/-! # Ordered searches used by the starting phase

First Fit returns the first acceptable bin. Best Fit returns an acceptable
bin of maximum assigned load, breaking ties by the supplied order.
-/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

noncomputable def firstAccept {α : Type*} (accept : α → Prop) : List α → Option α
  | [] => none
  | b :: rest => if accept b then some b else firstAccept accept rest

theorem firstAccept_none {α : Type*} (accept : α → Prop) (order : List α) :
    firstAccept accept order = none ↔ ∀ b ∈ order, ¬accept b := by
  classical
  induction order with
  | nil => simp [firstAccept]
  | cons b rest ih =>
    simp only [firstAccept]
    split_ifs with accepted <;> simp_all

theorem firstAccept_some {α : Type*} (accept : α → Prop) (order : List α) (b : α)
    (found : firstAccept accept order = some b) :
    accept b ∧ ∃ before after, order = before ++ b :: after ∧ ∀ a ∈ before, ¬accept a := by
  classical
  induction order with
  | nil => simp [firstAccept] at found
  | cons a rest ih =>
    simp only [firstAccept] at found
    split_ifs at found with accepted
    · have same := Option.some.inj found
      subst b
      exact ⟨accepted, [], rest, rfl, by simp⟩
    · obtain ⟨accepts, before, after, eq, rejects⟩ := ih found
      refine ⟨accepts, a :: before, after, by simp [eq], ?_⟩
      intro c member
      rcases List.mem_cons.mp member with rfl | old
      · exact accepted
      · exact rejects c old

theorem firstAccept_member {α : Type*} (accept : α → Prop) (order : List α) (b : α)
    (found : firstAccept accept order = some b) : b ∈ order ∧ accept b := by
  obtain ⟨accepted, before, after, rfl, _⟩ := firstAccept_some accept order b found
  exact ⟨by simp, accepted⟩

noncomputable def bestAccept {α : Type*} (load : α → ℝ) (accept : α → Prop) : List α → Option α
  | [] => none
  | b :: rest =>
      if accept b then
        match bestAccept load accept rest with
        | none => some b
        | some c => if load c ≤ load b then some b else some c
      else bestAccept load accept rest

theorem bestAccept_none {α : Type*} (load : α → ℝ) (accept : α → Prop) (order : List α) :
    bestAccept load accept order = none ↔ ∀ b ∈ order, ¬accept b := by
  classical
  induction order with
  | nil => simp [bestAccept]
  | cons b rest ih =>
    simp only [bestAccept]
    by_cases accepted : accept b
    · simp only [accepted, ite_true]
      cases bestAccept load accept rest <;> simp [accepted]
      split_ifs <;> simp
    · simp [accepted, ih]

theorem bestAccept_some {α : Type*} (load : α → ℝ) (accept : α → Prop) (order : List α) (b : α)
    (found : bestAccept load accept order = some b) :
    b ∈ order ∧ accept b ∧ ∀ c ∈ order, accept c → load c ≤ load b := by
  classical
  induction order generalizing b with
  | nil => simp [bestAccept] at found
  | cons a rest ih =>
    simp only [bestAccept] at found
    by_cases accepted : accept a
    · simp only [accepted, ite_true] at found
      cases tail : bestAccept load accept rest with
      | none =>
        rw [tail] at found
        have same := Option.some.inj found
        subst b
        refine ⟨by simp, accepted, ?_⟩
        intro c member accepts
        rcases List.mem_cons.mp member with rfl | old
        · rfl
        · exact False.elim ((bestAccept_none load accept rest).mp tail c old accepts)
      | some d =>
        rw [tail] at found
        dsimp only at found
        have choice := ih d tail
        split_ifs at found with fuller
        · have same := Option.some.inj found
          subst b
          refine ⟨by simp, accepted, ?_⟩
          intro c member accepts
          rcases List.mem_cons.mp member with rfl | old
          · rfl
          · exact (choice.2.2 c old accepts).trans fuller
        · have same := Option.some.inj found
          subst b
          refine ⟨List.mem_cons_of_mem _ choice.1, choice.2.1, ?_⟩
          intro c member accepts
          rcases List.mem_cons.mp member with rfl | old
          · exact (lt_of_not_ge fuller).le
          · exact choice.2.2 c old accepts
    · simp only [accepted, ite_false] at found
      have choice := ih b found
      refine ⟨List.mem_cons_of_mem _ choice.1, choice.2.1, ?_⟩
      intro c member accepts
      rcases List.mem_cons.mp member with rfl | old
      · exact False.elim (accepted accepts)
      · exact choice.2.2 c old accepts

noncomputable def allBins {m : ℕ} (s : State m) : List (Fin m) :=
  s.order ++ (Finset.univ.toList.filter fun b => b ∉ s.order)

theorem allBins_mem {m : ℕ} (s : State m) (b : Fin m) : b ∈ allBins s := by
  by_cases used : b ∈ s.order <;> simp [allBins, used]


end BinStretching.Starting
