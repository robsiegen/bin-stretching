module

public import BinStretching.StartingProgress

/-! # Preserved starting-phase state and progress -/

@[expose] public section

namespace BinStretching.Starting

structure Invariant {m : ℕ} (ε : ℝ) (xs : List ℝ) (s : State m) : Prop where
  ready : Ready ε xs s
  middle : MiddleInvariant s.tag
  balanced : (quarterCounts s.tag).Balanced
  normalized : Normalized s.tag

theorem initial_invariant {ε : ℝ} (hε : Admissible ε) (m : ℕ) : Invariant ε [] (initial m) := by
  refine ⟨initial_ready hε m, initial_middle m, ?_, ?_⟩
  · rw [show (initial m).tag = (fun _ => Tag.empty) from rfl, quarterCounts_empty]
    norm_num [QuarterCounts.Balanced]
  · simp [Normalized, CanMatch, initial, tagCount, count, quarterCounts, Tag.q2]

theorem Invariant.advance {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s t : State m} (before : Invariant ε xs s)
    (hε : Admissible ε) (nonneg : 0 ≤ x) (step : Starting.advance ε s x = some t) : Invariant ε (x :: xs) t := by
  have ready := advance_ready before.ready hε nonneg step
  unfold Starting.advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact ⟨ready, postprocess_middle (dispatch_middle before.ready hε before.middle choice found) choice,
      dispatch_postprocess_balanced before.ready hε before.middle before.balanced before.normalized choice found,
      postprocess_normalized ε _ choice⟩

theorem Invariant.progress {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m} (before : Invariant ε xs s)
    (hε : Admissible ε) (nonneg : 0 ≤ x) (size : x ≤ 12) (empty : ∃ b, s.tag b = .empty) :
    ∃ t, Starting.advance ε s x = some t ∧ Invariant ε (x :: xs) t := by
  obtain ⟨choice, selected⟩ := dispatch_progress before.ready hε size before.balanced before.normalized empty
  have step : Starting.advance ε s x = some (postprocess ε (put s choice.bin x choice.target) choice) := by
    simp only [Starting.advance, selected, Option.map_some]
  exact ⟨_, step, before.advance hε nonneg step⟩



end BinStretching.Starting
