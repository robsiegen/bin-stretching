module

public import BinStretching.StartingDominantReserve

/-! # A late complete bin stays physically unchanged before a First Fit switch -/

@[expose] public section

namespace BinStretching.Starting

theorem run_append {m : ℕ} (ε : ℝ) (s : State m) (xs ys : List ℝ) :
    run ε s (xs ++ ys) = (run ε s xs).bind (fun t => run ε t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, run]
    cases step : advance ε s x with
    | none => rfl
    | some next => simpa only [Option.bind_some] using ih next

theorem Result.late_complete_not_selected {m : ℕ} {ε x : ℝ} {past input : List ℝ}
    (before : Result m ε past) (after : Result m ε input) (hε : Admissible ε)
    (dense : DenseComplete ε before.final) (arrivals : List ℝ)
    (execution : run ε before.final arrivals = some after.final)
    (notFirstFit : ¬FirstFitGood ε after.final) (choice : Choice m)
    (found : dispatch ε after.final x = some choice)
    (noSix : ∀ i, (((postprocess ε (put after.final choice.bin x choice.target) choice).virtual i).map (bigWeight ε)).sum < 6)
    (b : Fin m) (new : before.final.tag b = .empty)
    (complete : (after.final.tag b).completeBin = true) : choice.bin ≠ b := by
  intro same
  subst b
  have rule := (dispatch_dense_routing choice found).1 complete
  by_cases small : x ≤ 5 + ε
  · exact notFirstFit (before.firstFitGood_of_opened_late after hε dense arrivals execution small choice found rule new)
  · have lower : 4 ≤ ((after.final.virtual choice.bin).map (bigWeight ε)).sum := by
      have units := (after.history.state.ready.contents choice.bin).big_units hε
      cases tag : after.final.tag choice.bin <;> simp_all [Tag.completeBin, Tag.bigUnits]; omega
    have incoming := bigWeight_above_nice (lt_of_not_ge small)
    have bound := noSix choice.bin
    rw [postprocess_bin_weight hε _ _ (bigWeight ε) (Or.inl rfl)] at bound
    simp only [put, Function.update_self, List.map_cons, List.sum_cons] at bound
    omega



end BinStretching.Starting
