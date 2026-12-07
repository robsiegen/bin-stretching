module

public import BinStretching.StartingHandoff

/-! # Frozen bins never receive another starting-phase item

The physical contents, virtual contents and assigned volume of every
already frozen bin are unchanged by every later step, including all
matching, transfer and swapping postprocessing.
-/

@[expose] public section

namespace BinStretching.Starting

def FrozenPreserved {m : ℕ} (s t : State m) : Prop :=
  ∀ b, s.tag b = .frozen → t.tag b = .frozen ∧ t.physical b = s.physical b ∧
    t.virtual b = s.virtual b ∧ t.assigned b = s.assigned b

theorem FrozenPreserved.refl {m : ℕ} (s : State m) : FrozenPreserved s s :=
  fun _ frozen => ⟨frozen, rfl, rfl, rfl⟩

theorem FrozenPreserved.trans {m : ℕ} {s t u : State m} (first : FrozenPreserved s t)
    (second : FrozenPreserved t u) : FrozenPreserved s u := by
  intro b frozen
  have one := first b frozen
  have two := second b one.1
  exact ⟨two.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1, two.2.2.2.trans one.2.2.2⟩

theorem frozenPreserved_relabel {m : ℕ} (s : State m) (tags : Partition m)
    (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) : FrozenPreserved s (relabel s tags) := by
  intro b frozen
  exact ⟨(changes b).frozen frozen, rfl, rfl, rfl⟩

theorem frozenPreserved_admitQuarter {m : ℕ} (s : State m) (b : Fin m) : FrozenPreserved s (admitQuarter s b) := by
  classical
  unfold admitQuarter
  split_ifs with transfer
  · exact frozenPreserved_relabel s _ (transfer_relabels s.tag b transfer.1)
  · exact .refl s

theorem frozenPreserved_normalizeState {m : ℕ} (s : State m) : FrozenPreserved s (normalizeState s) :=
  frozenPreserved_relabel s _ (normalizeState_run s).relabels

theorem frozenPreserved_swapped {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m} (data : SwapData ε s a b) :
    FrozenPreserved s (swapped data) := by
  intro i frozen
  have first : i ≠ a := by intro same; rw [same, data.firstTag] at frozen; contradiction
  have second : i ≠ b := by intro same; rw [same, data.secondTag] at frozen; contradiction
  simp [swapped, first, second, frozen]

theorem frozenPreserved_finishSwap {m : ℕ} (ε : ℝ) (s : State m) (a : Fin m) : FrozenPreserved s (finishSwap ε s a) := by
  classical
  unfold finishSwap
  split_ifs
  · exact frozenPreserved_swapped _
  · exact .refl s

theorem frozenPreserved_postprocess {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) :
    FrozenPreserved s (postprocess ε s choice) := by
  classical
  unfold postprocess
  split_ifs
  · exact frozenPreserved_normalizeState s
  · have normalized := (frozenPreserved_admitQuarter s choice.bin).trans (frozenPreserved_normalizeState _)
    unfold postprocessNew
    split_ifs
    · exact normalized.trans (frozenPreserved_finishSwap ε _ choice.bin)
    · exact normalized

theorem frozenPreserved_advance {m : ℕ} {ε x : ℝ} {s t : State m} (step : advance ε s x = some t) :
    FrozenPreserved s t := by
  unfold advance at step
  cases chosen : dispatch ε s x with
  | none => simp [chosen] at step
  | some choice =>
    simp only [chosen, Option.map_some, Option.some.injEq] at step
    subst t
    apply FrozenPreserved.trans (t := put s choice.bin x choice.target) ?_ (frozenPreserved_postprocess ε _ choice)
    intro b frozen
    have different : b ≠ choice.bin := by
      intro same
      have safe := (dispatch_safe ε s x choice chosen).1
      exact safe (same ▸ frozen)
    simpa only [put, Function.update_of_ne different] using (show s.tag b = .frozen ∧ s.physical b = s.physical b ∧
      s.virtual b = s.virtual b ∧ s.assigned b = s.assigned b from ⟨frozen, rfl, rfl, rfl⟩)



end BinStretching.Starting
