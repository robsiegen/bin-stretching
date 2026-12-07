module

public import BinStretching.StartingQuarterOrigins

/-! # Swap sources cannot coexist with unfinished quarter bins -/

@[expose] public section

namespace BinStretching.Starting

theorem Contents.niceThree_top_weight {ε : ℝ} {xs : List ℝ}
    (contents : Contents ε .niceThree xs) (hε : Admissible ε) :
    6 ≤ (xs.map (topWeight ε)).sum := by
  obtain ⟨x, y, z, extra, niceX, niceY, niceZ, _, eq⟩ := contents
  have := topWeight_above_nice hε niceX.1
  have := topWeight_above_nice hε niceY.1
  have := topWeight_above_nice hε niceZ.1
  simp only [eq, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

theorem dispatch_swappable_origin {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (choice : Choice m)
    (found : dispatch ε s x = some choice) (b : Fin m)
    (source : Swappable ε (put s choice.bin x choice.target) b) :
    Swappable ε s b ∨ (choice.target = .complete ∧
      tagCount s.tag .quarterOne = 0 ∧ tagCount s.tag .quarterTwo = 0) := by
  by_cases selected : b = choice.bin
  · subst b
    by_cases incomplete : (s.tag choice.bin).completeBin = false
    · right
      exact ⟨by simpa only [put, Function.update_self] using source.1,
        dispatch_new_source_noQuarter ready hε choice found incomplete source⟩
    · have active := (dispatch_safe ε s x choice found).1
      by_cases complete : s.tag choice.bin = .complete
      · exact Or.inl (put_existing_complete_swappable_origin hε ready.contents _ _ _ complete source)
      · have enough : 4 ≤ ((s.virtual choice.bin).map (topWeight ε)).sum := by
          have contents := ready.contents choice.bin
          cases tag : s.tag choice.bin <;> simp_all [Tag.completeBin]
          · exact contents.transferred_top_weight hε (by simp)
          · exact contents.transferred_top_weight hε (by simp)
          · exact (by omega : 4 ≤ 6).trans (contents.niceThree_top_weight hε)
        have three := source.top_weight hε
        simp only [put, Function.update_self, List.map_cons, List.sum_cons] at three
        omega
  · left
    simpa only [Swappable, put, Function.update_of_ne selected] using source

def SourceQuarterExclusion {m : ℕ} (ε : ℝ) (s : State m) : Prop :=
  ∀ b, Swappable ε s b → ∀ a, s.tag a ≠ .quarterOne ∧ s.tag a ≠ .quarterTwo

theorem initial_sourceQuarterExclusion (ε : ℝ) (m : ℕ) :
    SourceQuarterExclusion ε (initial m) := by
  intro b source
  have tag := source.1
  simp [initial] at tag

theorem postprocess_sourceQuarterExclusion {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (before : SourceQuarterExclusion ε s)
    (nonneg : 0 ≤ x) (choice : Choice m) (found : dispatch ε s x = some choice) :
    SourceQuarterExclusion ε (postprocess ε (put s choice.bin x choice.target) choice) := by
  intro b source a
  have placedSource := postprocess_swappable_origin (ready.dispatched hε nonneg choice found) hε choice b source
  have absent : ¬((postprocess ε (put s choice.bin x choice.target) choice).tag a = .quarterOne ∨
      (postprocess ε (put s choice.bin x choice.target) choice).tag a = .quarterTwo) := by
    intro unfinished
    have origin := postprocess_unfinished_origin ε (put s choice.bin x choice.target) choice a unfinished
    have placedQuarter := unfinished
    rw [← origin] at placedQuarter
    rcases dispatch_swappable_origin ready hε choice found b placedSource with old | ⟨target, singles, pairs⟩
    · by_cases selected : a = choice.bin
      · subst a
        simp only [put, Function.update_self] at placedQuarter
        rcases dispatch_unfinished_target choice found placedQuarter with ⟨_, rule⟩ | ⟨_, oldQuarter⟩
        · have small := (postprocess_swaps_newQuarter ready hε nonneg choice found rule b old).1
          rw [small] at unfinished
          simp at unfinished
        · exact (before b old choice.bin).1 oldQuarter
      · simp only [put, Function.update_of_ne selected] at placedQuarter
        exact placedQuarter.elim (before b old a).1 (before b old a).2
    · by_cases selected : a = choice.bin
      · subst a
        simp [put, target] at placedQuarter
      · simp only [put, Function.update_of_ne selected] at placedQuarter
        exact placedQuarter.elim ((tagCount_zero_iff s.tag _).mp singles a)
          ((tagCount_zero_iff s.tag _).mp pairs a)
  exact ⟨fun one => absent (Or.inl one), fun two => absent (Or.inr two)⟩

theorem advance_sourceQuarterExclusion {m : ℕ} {ε x : ℝ} {xs : List ℝ} {s t : State m}
    (ready : Ready ε xs s) (hε : Admissible ε) (before : SourceQuarterExclusion ε s)
    (nonneg : 0 ≤ x) (step : advance ε s x = some t) : SourceQuarterExclusion ε t := by
  unfold advance at step
  cases found : dispatch ε s x with
  | none => simp [found] at step
  | some choice =>
    simp only [found, Option.map_some, Option.some.injEq] at step
    subst t
    exact postprocess_sourceQuarterExclusion ready hε before nonneg choice found

theorem run_sourceQuarterExclusion {m : ℕ} {ε : ℝ} {past : List ℝ} {s t : State m}
    (ready : Ready ε past s) (hε : Admissible ε) (before : SourceQuarterExclusion ε s)
    (input : List ℝ) (nonneg : ∀ x ∈ input, 0 ≤ x) (execution : run ε s input = some t) :
    SourceQuarterExclusion ε t := by
  induction input generalizing past s with
  | nil => simp only [run, Option.some.injEq] at execution; subst t; exact before
  | cons x rest ih =>
    simp only [run] at execution
    cases step : advance ε s x with
    | none => simp [step] at execution
    | some next =>
      simp only [step, Option.bind_some] at execution
      exact ih (advance_ready ready hε (nonneg x (by simp)) step)
        (advance_sourceQuarterExclusion ready hε before (nonneg x (by simp)) step)
        (fun y member => nonneg y (List.mem_cons_of_mem _ member)) execution

theorem Result.sourceQuarterExclusion {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε) : SourceQuarterExclusion ε result.final :=
  run_sourceQuarterExclusion (initial_ready hε m) hε (initial_sourceQuarterExclusion ε m)
    result.consumed result.consumed_nonneg result.trace.run

theorem Result.no_source_with_quarters {m : ℕ} {ε : ℝ} {input : List ℝ}
    (result : Result m ε input) (hε : Admissible ε)
    (quarters : 0 < tagCount result.final.tag .quarterOne ∨ 0 < tagCount result.final.tag .quarterTwo) :
    ¬∃ b, Swappable ε result.final b := by
  rintro ⟨b, source⟩
  have excluded := result.sourceQuarterExclusion hε b source
  have singles := (tagCount_zero_iff result.final.tag .quarterOne).mpr (fun a => (excluded a).1)
  have pairs := (tagCount_zero_iff result.final.tag .quarterTwo).mpr (fun a => (excluded a).2)
  omega

end BinStretching.Starting
