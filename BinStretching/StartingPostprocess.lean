module

public import BinStretching.StartingRelabel
public import BinStretching.StartingSwap

/-! # Automatic matching, cleanup and virtual swapping

The choice of a valid matching, or of a permitted portion in a virtual
swap, is unspecified in the paper. Classical choice fixes such a choice.
-/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

noncomputable def normalizeState {m : ℕ} (s : State m) : State m :=
  relabel s (Classical.choose (normalization_exists s.tag))

theorem normalizeState_run {m : ℕ} (s : State m) : Normalization s.tag (normalizeState s).tag :=
  (Classical.choose_spec (normalization_exists s.tag)).1

theorem normalizeState_normalized {m : ℕ} (s : State m) : Normalized (normalizeState s).tag :=
  (Classical.choose_spec (normalization_exists s.tag)).2

theorem Ready.normalizeState {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) : Ready ε xs (Starting.normalizeState s) :=
  before.relabel hε _ (Starting.normalizeState_run s).relabels

def HasSwap {m : ℕ} (ε : ℝ) (s : State m) (a : Fin m) : Prop :=
  ∃ b, Nonempty (SwapData ε s a b)

noncomputable def finishSwap {m : ℕ} (ε : ℝ) (s : State m) (a : Fin m) : State m :=
  if available : HasSwap ε s a then
    swapped (Classical.choice (Classical.choose_spec available))
  else s

theorem finishSwap_physical {m : ℕ} (ε : ℝ) (s : State m) (a : Fin m) :
    (finishSwap ε s a).physical = s.physical := by
  unfold finishSwap
  split_ifs <;> rfl

theorem Ready.finishSwap {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (a : Fin m) : Ready ε xs (Starting.finishSwap ε s a) := by
  unfold Starting.finishSwap
  split_ifs with available
  · exact before.swap hε _
  · exact before

theorem finishSwap_mandatory {m : ℕ} {ε : ℝ} {s : State m} {a : Fin m} (available : HasSwap ε s a) :
    (finishSwap ε s a).tag a = .small ∧
      ∃ b, (finishSwap ε s a).tag b = .frozen ∧ 14 + 2 * ε < (finishSwap ε s a).assigned b := by
  let b := Classical.choose available
  let data : SwapData ε s a b := Classical.choice (Classical.choose_spec available)
  have eq : finishSwap ε s a = swapped data := by simp only [finishSwap, dite_eq_left available]; rfl
  rw [eq]
  constructor
  · simp [swapped, data.distinct]
  · exact ⟨b, by simp [swapped], swapped_frozen_volume data⟩


noncomputable def postprocessNew {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) : State m :=
  let normalized := normalizeState (admitQuarter s choice.bin)
  if choice.rule = .quarterEmpty then finishSwap ε normalized choice.bin else normalized

/-- Admission is checked only when entering a quarter-five class. Adding to
an already complete bin is not a new admission. -/
noncomputable def postprocess {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) : State m :=
  if choice.rule = .complete then normalizeState s else postprocessNew ε s choice

theorem Ready.postprocess {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (choice : Choice m) : Ready ε xs (Starting.postprocess ε s choice) := by
  classical
  unfold Starting.postprocess
  split_ifs with existing
  · exact before.normalizeState hε
  ·
    have ready := (before.admitQuarter hε choice.bin).normalizeState hε
    unfold Starting.postprocessNew
    split_ifs
    · exact ready.finishSwap hε choice.bin
    · exact ready

theorem postprocess_physical {m : ℕ} (ε : ℝ) (s : State m) (choice : Choice m) :
    (postprocess ε s choice).physical = s.physical := by
  classical
  unfold postprocess
  split_ifs with existing
  · rfl
  ·
    unfold postprocessNew
    split_ifs
    all_goals try rw [finishSwap_physical]
    all_goals change (admitQuarter s choice.bin).physical = s.physical
    all_goals unfold admitQuarter; split_ifs <;> rfl

end BinStretching.Starting
