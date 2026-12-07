module

public import BinStretching.StartingLowGeometry

/-! # A bounded accounting potential that decreases under all cleanup relabels

Adding four epsilon per single-quarter bin and subtracting eight epsilon
per quarter-pair bin pays for every transfer. This avoids counting the
number of matching and cleanup operations in a transition update.
-/

@[expose] public section

namespace BinStretching.Starting

open scoped BigOperators
attribute [local instance] Classical.propDecidable

noncomputable def levelCost {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : ℝ :=
  (if (s.tag b).regular then accountingLevel ε s b else 0) +
    (if (s.tag b).heavyComplete then 3 + ε else 0) +
    (if (s.tag b).q1 then 4 * ε else 0) - (if (s.tag b).q2 then 8 * ε else 0)

noncomputable def levelPotential {m : ℕ} (ε : ℝ) (s : State m) : ℝ := ∑ b, levelCost ε s b

theorem levelPotential_formula {m : ℕ} (ε : ℝ) (s : State m) :
    levelPotential ε s = regularLevelSum ε s + (3 + ε) * count s.tag Tag.heavyComplete +
      4 * ε * ((count s.tag Tag.q1 : ℝ) - 2 * count s.tag Tag.q2) := by
  simp only [levelPotential, levelCost, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_tag_weight]
  unfold regularLevelSum
  ring

theorem levelCost_bounds {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (b : Fin m) :
    0 ≤ levelCost ε s b ∧ levelCost ε s b ≤ 7 := by
  have content := ready.contents b
  cases tag : s.tag b
  all_goals simp only [levelCost, tag, Tag.regular, Tag.heavyComplete, Tag.q1, Tag.q2,
    accountingLevel, Bool.false_eq_true, ite_true, ite_false, zero_add, add_zero, sub_zero]
  · norm_num
  · have upper := ready.upper b (by simp [tag])
    rw [tag] at content
    constructor
    · exact (show 0 ≤ 4 - 4 * ε by linarith [hε.2]).trans (le_max_left _ _)
    · apply max_le <;> linarith [content.2.2, hε.1]
  · have q := (originalQuarter_spec ready b (by simp [tag, Tag.q1])).1
    constructor <;> linarith [q.1, q.2, hε.1, hε.2]
  · constructor <;> linarith [hε.1, hε.2]
  · have q := (originalQuarter_spec ready b (by simp [tag, Tag.q1])).1
    constructor <;> linarith [q.1, q.2, hε.1, hε.2]
  · have q := (originalQuarter_spec ready b (by simp [tag, Tag.q1])).1
    constructor <;> linarith [q.1, q.2, hε.1, hε.2]
  all_goals constructor <;> linarith [hε.1, hε.2]

theorem originalQuarter_congr {m : ℕ} {ε : ℝ} {s t : State m} (b : Fin m)
    (tag : s.tag b = t.tag b) (virtual : s.virtual b = t.virtual b) :
    originalQuarter ε s b = originalQuarter ε t b := by
  simp only [originalQuarter, tag, virtual]

theorem levelCost_congr {m : ℕ} {ε : ℝ} {s t : State m} (b : Fin m)
    (tag : s.tag b = t.tag b) (assigned : s.assigned b = t.assigned b)
    (virtual : s.virtual b = t.virtual b) : levelCost ε s b = levelCost ε t b := by
  simp only [levelCost, accountingLevel, tag, assigned, originalQuarter_congr b tag virtual]

theorem levelCost_relabel_le {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (tags : Partition m) (b : Fin m)
    (change : CompletionRelabel (s.tag b) (tags b)) :
    levelCost ε (relabel s tags) b ≤ levelCost ε s b := by
  rcases change with same | ⟨after, before | before | before⟩
  · exact (levelCost_congr (s := relabel s tags) (t := s) b same.symm rfl rfl).le
  · have q := (originalQuarter_spec ready b (by simp [before, Tag.q1])).1
    simp only [levelCost, accountingLevel, relabel, after, before, Tag.regular, Tag.heavyComplete,
      Tag.q1, Tag.q2, Bool.false_eq_true, ite_true, ite_false, zero_add, add_zero, sub_zero]
    linarith [q.1]
  · have q := (originalQuarter_spec ready b (by simp [before, Tag.q1])).1
    simp only [levelCost, accountingLevel, relabel, after, before, Tag.regular, Tag.heavyComplete,
      Tag.q1, Tag.q2, Bool.false_eq_true, ite_true, ite_false, zero_add, add_zero, sub_zero]
    linarith [q.1]
  · simp only [levelCost, accountingLevel, relabel, after, before, Tag.regular, Tag.heavyComplete,
      Tag.q1, Tag.q2, Bool.false_eq_true, ite_true, ite_false, zero_add, add_zero, sub_zero]
    linarith [hε.2]

theorem levelPotential_relabel_le {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) :
    levelPotential ε (relabel s tags) ≤ levelPotential ε s :=
  Finset.sum_le_sum (fun b _ => levelCost_relabel_le ready hε tags b (changes b))

theorem levelPotential_changed {m : ℕ} {ε : ℝ} {xs ys : List ℝ} {s t : State m}
    (before : Ready ε xs s) (after : Ready ε ys t) (hε : Admissible ε) (changed : Finset (Fin m))
    (outside : ∀ b, b ∉ changed → levelCost ε t b = levelCost ε s b) :
    levelPotential ε t ≤ levelPotential ε s + 7 * changed.card := by
  have point (b : Fin m) : levelCost ε t b ≤ levelCost ε s b + if b ∈ changed then 7 else 0 := by
    by_cases member : b ∈ changed
    · simp only [member, ite_true]
      linarith [(levelCost_bounds before hε b).1, (levelCost_bounds after hε b).2]
    · simp only [member, ite_false, add_zero, outside b member, le_refl]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun b _ => point b)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_comm, levelPotential] using total

theorem levelPotential_put {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (nonneg : 0 ≤ x)
    (choice : Choice m) (found : dispatch ε s x = some choice) :
    levelPotential ε (put s choice.bin x choice.target) ≤ levelPotential ε s + 7 := by
  have change := levelPotential_changed ready (ready.dispatched hε nonneg choice found) hε {choice.bin}
    (by
      intro b outside
      have different : b ≠ choice.bin := by simpa only [Finset.mem_singleton] using outside
      exact levelCost_congr b (by simp [put, different]) (by simp [put, different]) (by simp [put, different]))
  simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using change

theorem levelPotential_swap {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} {a b : Fin m}
    (ready : Ready ε xs s) (hε : Admissible ε) (data : SwapData ε s a b) :
    levelPotential ε (swapped data) ≤ levelPotential ε s + 14 := by
  have change := levelPotential_changed ready (ready.swap hε data) hε {a, b} (by
    intro i outside
    have first : i ≠ a := fun eq => outside (by simp [eq])
    have second : i ≠ b := fun eq => outside (by simp [eq])
    exact levelCost_congr i (by simp [swapped, first, second])
      (by simp [swapped, first, second]) (by simp [swapped, first, second]))
  have card : ({a, b} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
  have realCard : (({a, b} : Finset (Fin m)).card : ℝ) ≤ 2 := by exact_mod_cast card
  linarith

theorem levelPotential_postprocess {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (choice : Choice m) :
    levelPotential ε (postprocess ε s choice) ≤ levelPotential ε s + 14 := by
  have normalized (t : State m) {ys : List ℝ} (good : Ready ε ys t) :
      levelPotential ε (normalizeState t) ≤ levelPotential ε t :=
    levelPotential_relabel_le good hε _ (normalizeState_run t).relabels
  have admitted : levelPotential ε (admitQuarter s choice.bin) ≤ levelPotential ε s := by
    unfold admitQuarter
    split_ifs with guard
    · exact levelPotential_relabel_le ready hε _ (transfer_relabels _ _ guard.1)
    · rfl
  have finish (t : State m) (good : Ready ε xs t) (a : Fin m) :
      levelPotential ε (finishSwap ε t a) ≤ levelPotential ε t + 14 := by
    unfold finishSwap
    split_ifs with available
    · exact levelPotential_swap good hε _
    · linarith
  unfold postprocess
  split_ifs
  · linarith [normalized s ready]
  · have first := normalized (admitQuarter s choice.bin) (ready.admitQuarter hε _)
    have good := (ready.admitQuarter hε choice.bin).normalizeState hε
    unfold postprocessNew
    split_ifs
    · have bound := finish _ good choice.bin
      dsimp only at *
      linarith
    · linarith

theorem levelPotential_advance {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s t : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (nonneg : 0 ≤ x) (step : advance ε s x = some t) :
    levelPotential ε t ≤ levelPotential ε s + 21 := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    linarith [levelPotential_put ready hε nonneg choice found,
      levelPotential_postprocess (ready.dispatched hε nonneg choice found) hε choice]

end BinStretching.Starting
