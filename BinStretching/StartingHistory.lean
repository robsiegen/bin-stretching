module

public import BinStretching.StartingSmallBound

/-! # The complete proved history invariants of the prescribed starting phase -/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

structure HistoryInvariant {m : ℕ} (ε : ℝ) (xs : List ℝ) (s : State m) : Prop where
  state : Invariant ε xs s
  nice : NiceInvariant s.tag
  priority : QuarterPriority s.tag
  bare : BareInvariant s.tag
  used : Used s
  smallRejection : SmallRejection ε s

theorem initial_history {ε : ℝ} (hε : Admissible ε) (m : ℕ) : HistoryInvariant ε [] (initial m) := by
  refine ⟨initial_invariant hε m, initial_nice m, initial_priority m, ?_, initial_used m, initial_smallRejection ε m⟩
  left; simp [initial, tagCount, count]

theorem HistoryInvariant.advance {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s t : State m} (before : HistoryInvariant ε xs s)
    (hε : Admissible ε) (nonneg : 0 ≤ x) (step : Starting.advance ε s x = some t) : HistoryInvariant ε (x :: xs) t := by
  have state := before.state.advance hε nonneg step
  have nice := advance_nice before.state.ready hε before.nice step
  have priority := advance_priority before.state.ready hε before.priority step
  unfold Starting.advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    have contents := dispatch_contents hε nonneg before.state.ready.contents choice found
    have nonempty : choice.target ≠ .empty := by
      intro empty
      rw [empty] at contents
      change x :: s.virtual choice.bin = [] at contents
      contradiction
    have bare := dispatch_bare before.state.ready hε before.bare choice found
    have used := put_used before.used choice.bin x choice.target nonempty
    have rejects := dispatch_smallRejection before.state.ready hε before.used before.bare before.state.middle
      before.smallRejection nonneg choice found
    have after := postprocess_bare_used_small bare used rejects choice
    exact ⟨state, nice, priority, after.1, after.2.1, after.2.2⟩

theorem run_history {m : ℕ} {ε : ℝ} {past : List ℝ} {s t : State m} (before : HistoryInvariant ε past s)
    (hε : Admissible ε) (input : List ℝ) (nonneg : ∀ x ∈ input, 0 ≤ x)
    (success : run ε s input = some t) : HistoryInvariant ε (input.reverse ++ past) t := by
  induction input generalizing past s with
  | nil =>
    simp only [run, Option.some.injEq] at success
    subst t; exact before
  | cons x rest ih =>
    simp only [run] at success
    cases step : advance ε s x with
    | none => simp [step] at success
    | some next =>
      simp only [step, Option.bind_some] at success
      have after := before.advance hε (nonneg x (by simp)) step
      have result := ih after (fun y member => nonneg y (List.mem_cons_of_mem x member)) success
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using result

theorem run_initial_history {m : ℕ} {ε : ℝ} (hε : Admissible ε) (input : List ℝ)
    (nonneg : ∀ x ∈ input, 0 ≤ x) (t : State m) (success : run ε (initial m) input = some t) :
    HistoryInvariant ε input.reverse t := by
  simpa only [List.append_nil] using run_history (initial_history hε m) hε input nonneg success


end BinStretching.Starting
