module

public import BinStretching.StartingRun

/-! # The compulsory swap after opening a quarter bin

The source condition is exactly a complete bin with a big item and only
zero-top-weight companion items. Rejection by Step 1 supplies the volume
inequality needed by the swap; it is not an extra assumption on the input.
-/

@[expose] public section

namespace BinStretching.Starting

def Swappable {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : Prop :=
  s.tag b = .complete ∧ ∃ big smalls, ItemKind.big.Range ε big ∧
    (s.virtual b).Perm (big :: smalls) ∧ ∀ x ∈ smalls, topWeight ε x = 0




theorem CompletionRelabel.rigid {a b : Tag} (change : CompletionRelabel a b)
    (first : a ≠ .quarterBig) (second : a ≠ .quarterOneFive) (third : a ≠ .quarterTwoFive) : b = a := by
  rcases change with eq | ⟨_, old | old | old⟩
  · exact eq.symm
  · contradiction
  · contradiction
  · contradiction

theorem normalizeState_rigid {m : ℕ} (s : State m) (b : Fin m)
    (first : s.tag b ≠ .quarterBig) (second : s.tag b ≠ .quarterOneFive) (third : s.tag b ≠ .quarterTwoFive) :
    (normalizeState s).tag b = s.tag b :=
  ((normalizeState_run s).relabels b).rigid first second third

theorem admitQuarter_unchanged {m : ℕ} (s : State m) (b : Fin m) (notFive : s.tag b ≠ .quarterOneFive) :
    admitQuarter s b = s := by
  classical
  simp [admitQuarter, notFive]

theorem newQuarter_hasSwap {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (nonneg : 0 ≤ x) (choice : Choice m)
    (found : dispatch ε s x = some choice) (rule : choice.rule = .quarterEmpty)
    (b : Fin m) (candidate : Swappable ε s b) :
    HasSwap ε (normalizeState (admitQuarter (put s choice.bin x choice.target) choice.bin)) choice.bin := by
  obtain ⟨kind, empty, target, rejected⟩ := dispatch_quarterEmpty choice found rule
  obtain ⟨sourceTag, big, smalls, bigSize, sourceContents, zero⟩ := candidate
  have different : b ≠ choice.bin := by
    intro eq
    rw [eq, empty] at sourceTag
    contradiction
  let placed := put s choice.bin x choice.target
  have firstTag : placed.tag choice.bin = .quarterOne := by simp [placed, put, target]
  have secondTag : placed.tag b = .complete := by simp [placed, put, different, sourceTag]
  have noAdmission : admitQuarter placed choice.bin = placed :=
    admitQuarter_unchanged placed choice.bin (by simp [firstTag])
  change HasSwap ε (normalizeState (admitQuarter placed choice.bin)) choice.bin
  rw [noAdmission]
  let normalized := normalizeState placed
  have normalizedFirst : normalized.tag choice.bin = .quarterOne := by
    rw [normalizeState_rigid placed choice.bin (by simp [firstTag]) (by simp [firstTag]) (by simp [firstTag])]
    exact firstTag
  have normalizedSecond : normalized.tag b = .complete := by
    rw [normalizeState_rigid placed b (by simp [secondTag]) (by simp [secondTag]) (by simp [secondTag])]
    exact secondTag
  have ready := (before.dispatched hε nonneg choice found).normalizeState hε
  refine ⟨b, swap_data_exists ready hε choice.bin b normalizedFirst normalizedSecond big smalls bigSize ?_ zero ?_⟩
  · simpa only [normalizeState, relabel, placed, put, Function.update_of_ne different] using sourceContents
  · have failed := stepOne_rejects_complete rejected b sourceTag
    have emptyLoad := before.empty_assigned choice.bin empty
    simp only [normalizeState, relabel, put, Function.update_self, Function.update_of_ne different, emptyLoad]
    linarith

theorem postprocess_swaps_newQuarter {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (before : Ready ε xs s)
    (hε : Admissible ε) (nonneg : 0 ≤ x) (choice : Choice m)
    (found : dispatch ε s x = some choice) (rule : choice.rule = .quarterEmpty)
    (b : Fin m) (candidate : Swappable ε s b) :
    let next := postprocess ε (put s choice.bin x choice.target) choice
    next.tag choice.bin = .small ∧ ∃ c, next.tag c = .frozen ∧ 14 + 2 * ε < next.assigned c := by
  classical
  unfold postprocess
  split_ifs with existing
  · have impossible := existing.symm.trans rule
    contradiction
  ·
    have available := newQuarter_hasSwap before hε nonneg choice found rule b candidate
    simpa only [postprocessNew, rule, ite_true] using finishSwap_mandatory available

end BinStretching.Starting
