module

public import BinStretching.StartingSmallVolume

/-! # Best Fit strictly beats acceptable bins preceding its selection

This includes zero-sized items: used bins precede empty bins, and a tie
cannot make Best Fit prefer an empty bin over an acceptable used bin.
-/

@[expose] public section

namespace BinStretching.Starting

theorem bestAccept_after_prefix {α : Type*} (load : α → ℝ) (accept : α → Prop)
    (front rest : List α) (b : α) (absent : b ∉ front)
    (found : bestAccept load accept (front ++ rest) = some b) :
    ∀ a ∈ front, accept a → load a < load b := by
  classical
  induction front with
  | nil => simp
  | cons a tail ih =>
    simp only [List.mem_cons, not_or] at absent
    simp only [List.cons_append, bestAccept] at found
    by_cases accepted : accept a
    · simp only [accepted, ite_true] at found
      cases chosen : bestAccept load accept (tail ++ rest) with
      | none =>
        simp only [chosen, Option.some.injEq] at found
        exact False.elim (absent.1 found.symm)
      | some c =>
        simp only [chosen] at found
        split_ifs at found with fuller
        · have same := Option.some.inj found
          exact False.elim (absent.1 same.symm)
        · have same := Option.some.inj found
          subst c
          have later := ih absent.2 chosen
          intro d member accepts
          rcases List.mem_cons.mp member with rfl | old
          · exact lt_of_not_ge fuller
          · exact later d old accepts
    · simp only [accepted, ite_false] at found
      have later := ih absent.2 found
      intro d member accepts
      rcases List.mem_cons.mp member with rfl | old
      · exact False.elim (accepted accepts)
      · exact later d old accepts

theorem Ready.bestAccept_nonempty {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (used : Used s) (accept : Fin m → Prop) (b : Fin m)
    (found : bestAccept s.assigned accept (allBins s) = some b)
    (a : Fin m) (live : s.tag a ≠ .empty) (accepts : accept a) : s.tag b ≠ .empty := by
  intro empty
  have absent : b ∉ s.order := by rw [used b]; exact not_not_intro empty
  have member : a ∈ s.order := (used a).mpr live
  have strict := bestAccept_after_prefix s.assigned accept s.order _ b absent found a member accepts
  have zero := ready.empty_assigned b empty
  have nonneg := ready.account.1 a
  linarith

end BinStretching.Starting
