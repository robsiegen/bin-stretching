module

public import BinStretching.StartingLargeDispatch

/-! # The large-weight invariant survives matching, cleanup and swaps -/

@[expose] public section

namespace BinStretching.Starting

theorem Contents.transferred_large_weight {ε : ℝ} {xs : List ℝ} {tag : Tag}
    (contents : Contents ε tag xs) (hε : Admissible ε)
    (origin : tag = .quarterBig ∨ tag = .quarterOneFive ∨ tag = .quarterTwoFive) :
    4 ≤ (xs.map (largeWeight ε)).sum := by
  rcases origin with rfl | rfl | rfl
  · exact contents.quarterBig_large_weight hε
  · obtain ⟨q, _, five⟩ := contents; exact five.large_weight hε
  · obtain ⟨q, r, _, _, five⟩ := contents; exact five.large_weight hε

theorem relabel_largeWeight {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (before : LargeWeightInvariant ε s)
    (tags : Partition m) (changes : ∀ b, CompletionRelabel (s.tag b) (tags b)) :
    LargeWeightInvariant ε (relabel s tags) := by
  intro b completed
  change tags b = .complete ∨ tags b = .frozen at completed
  change 4 ≤ ((s.virtual b).map (largeWeight ε)).sum
  rcases changes b with eq | ⟨_, origin⟩
  · apply before b
    simpa only [eq] using completed
  · exact (contents b).transferred_large_weight hε origin

theorem admitQuarter_largeWeight {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (before : LargeWeightInvariant ε s) (b : Fin m) :
    LargeWeightInvariant ε (admitQuarter s b) := by
  classical
  unfold admitQuarter
  split_ifs with transfer
  · exact relabel_largeWeight hε contents before _ (transfer_relabels s.tag b transfer.1)
  · exact before

theorem normalizeState_largeWeight {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (contents : ContentsInvariant ε s) (before : LargeWeightInvariant ε s) :
    LargeWeightInvariant ε (normalizeState s) :=
  relabel_largeWeight hε contents before _ (normalizeState_run s).relabels

theorem swapped_largeWeight {m : ℕ} {ε : ℝ} {s : State m} {a b : Fin m}
    (hε : Admissible ε) (before : LargeWeightInvariant ε s) (data : SwapData ε s a b) :
    LargeWeightInvariant ε (swapped data) := by
  intro i completed
  by_cases second : i = b
  · subst i
    simp only [swapped, Function.update_self, List.map_cons, List.sum_cons, largeWeight_dominant hε data.bigSize.1]
    omega
  by_cases first : i = a
  · subst i; simp [swapped, second] at completed
  · simp only [swapped, Function.update_of_ne first, Function.update_of_ne second] at completed ⊢
    exact before i completed

theorem finishSwap_largeWeight {m : ℕ} {ε : ℝ} {s : State m}
    (hε : Admissible ε) (before : LargeWeightInvariant ε s) (a : Fin m) :
    LargeWeightInvariant ε (finishSwap ε s a) := by
  classical
  unfold finishSwap
  split_ifs
  · exact swapped_largeWeight hε before _
  · exact before

theorem postprocess_largeWeight {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (before : LargeWeightInvariant ε s) (choice : Choice m) :
    LargeWeightInvariant ε (postprocess ε s choice) := by
  classical
  unfold postprocess
  split_ifs
  · exact normalizeState_largeWeight hε ready.contents before
  · have admitted := admitQuarter_largeWeight hε ready.contents before choice.bin
    have admittedReady := ready.admitQuarter hε choice.bin
    have normalized := normalizeState_largeWeight hε admittedReady.contents admitted
    unfold postprocessNew
    split_ifs
    · exact finishSwap_largeWeight hε normalized choice.bin
    · exact normalized

theorem advance_largeWeight {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s t : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (before : LargeWeightInvariant ε s) (nonneg : 0 ≤ x)
    (step : advance ε s x = some t) : LargeWeightInvariant ε t := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact postprocess_largeWeight (ready.dispatched hε nonneg choice found) hε
      (dispatch_largeWeight hε ready.contents before choice found) choice

theorem run_largeWeight {m : ℕ} {ε : ℝ} {past : List ℝ} {s t : State m}
    (ready : Ready ε past s) (hε : Admissible ε) (before : LargeWeightInvariant ε s)
    (input : List ℝ) (nonneg : ∀ x ∈ input, 0 ≤ x) (execution : run ε s input = some t) :
    LargeWeightInvariant ε t := by
  induction input generalizing past s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact before
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact ih (advance_ready ready hε (nonneg x (by simp)) step)
        (advance_largeWeight ready hε before (nonneg x (by simp)) step)
        (fun y member => nonneg y (List.mem_cons_of_mem _ member)) execution

theorem Result.consumed_nonneg {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input) :
    ∀ x ∈ result.consumed, 0 ≤ x := by
  intro x member
  have actual := result.items.mem_iff.mpr member
  obtain ⟨b, _, inBin⟩ := List.mem_flatMap.mp actual
  exact result.history.state.ready.physical.1 b x inBin

theorem Result.large_weight_invariant {m : ℕ} {ε : ℝ} {input : List ℝ} (result : Result m ε input)
    (hε : Admissible ε) : LargeWeightInvariant ε result.final :=
  run_largeWeight (initial_ready hε m) hε (initial_largeWeight ε m) result.consumed result.consumed_nonneg result.trace.run

end BinStretching.Starting
