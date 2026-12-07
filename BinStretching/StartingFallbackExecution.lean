module

public import BinStretching.StartingPhysicalWeights

/-! # Prescribed-first execution with explicit unclassified fallback bins

An unclassified bin uses the otherwise unused `empty` label in `raw`, but is
recorded in `other`. Such a bin is excluded from all label-based queries. It
can still become large-complete unless it has an unresolved quarter-bin history.
`quarterOther` records that history; Best Fit at last resort still searches it.
Thus the representation does not treat an occupied fallback bin as empty.
-/

@[expose] public section

namespace BinStretching.Starting.Fallback

attribute [local instance] Classical.propDecidable

structure State (m : ℕ) where
  raw : Starting.State m
  other : Finset (Fin m)
  quarterOther : Finset (Fin m)

def ofStarting {m : ℕ} (s : Starting.State m) : State m := ⟨s, ∅, ∅⟩

def maskQuery {m : ℕ} (s : State m) (query : Query m) : Query m :=
  { query with eligible := fun b => query.eligible b ∧ (query.rule = .bestComplete ∨ b ∉ s.other) ∧ (b ∈ s.other → b ∉ s.quarterOther) }

noncomputable def queries {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) : List (Query m) :=
  (stepOneQueries ε s.raw (classify ε x) x ++ stepTwoQueries ε s.raw x (classify ε x)).map (maskQuery s)

noncomputable def dispatch {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) : Option (Choice m) :=
  runQueries ε s.raw x (queries ε s x)

noncomputable def prescribed {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (choice : Choice m) : State m :=
  ⟨postprocess ε (put s.raw choice.bin x choice.target) choice, s.other.erase choice.bin, s.quarterOther.erase choice.bin⟩

/-- A quarter-first half bin has not yet been legally removed from the quarter family.
A half-first bin that subsequently received a quarter has no such earlier membership. -/
noncomputable def quarterRestricted {m : ℕ} (ε : ℝ) (s : State m) (b : Fin m) : Prop :=
  (s.raw.tag b = .halfQuarter ∧ ∃ q, (s.raw.virtual b).getLast? = some q ∧ classify ε q = .quarter) ∨
    b ∈ s.quarterOther

noncomputable def fallbackTag {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (b : Fin m) : Tag :=
  if quarterRestricted ε s b then .empty
  else if LargeComplete ε (x :: s.raw.virtual b) then .complete
  else if s.raw.tag b = .niceOne ∧ classify ε x = .nice then .niceTwo
  else .empty

noncomputable def fallback {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (b : Fin m) : State m :=
  let target := fallbackTag ε s x b
  ⟨put s.raw b x target, if target = .empty then insert b s.other else s.other.erase b,
    if quarterRestricted ε s b then insert b s.quarterOther else s.quarterOther⟩

noncomputable def advance {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) : Option (State m) :=
  match dispatch ε s x with
  | some choice => some (prescribed ε s x choice)
  | none => (lastResort ε s.raw x).map (fallback ε s x)

theorem dispatch_safe {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (found : dispatch ε s x = some choice) : Safe ε s.raw x choice :=
  runQueries_safe ε s.raw x (queries ε s x) choice found

theorem dispatch_member {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (found : dispatch ε s x = some choice) :
    ∃ query ∈ stepOneQueries ε s.raw (classify ε x) x ++ stepTwoQueries ε s.raw x (classify ε x),
      runQuery ε s.raw x (maskQuery s query) = some choice := by
  obtain ⟨query, member, selected⟩ := runQueries_member ε s.raw x _ choice found
  change query ∈ (stepOneQueries ε s.raw (classify ε x) x ++ stepTwoQueries ε s.raw x (classify ε x)).map (maskQuery s) at member
  obtain ⟨original, originalMember, same⟩ := List.mem_map.mp member
  subst query
  exact ⟨original, originalMember, selected⟩

theorem dispatch_spec {m : ℕ} {ε x : ℝ} {s : State m} {choice : Choice m}
    (found : dispatch ε s x = some choice) :
    ∃ query ∈ stepOneQueries ε s.raw (classify ε x) x ++ stepTwoQueries ε s.raw x (classify ε x),
      query.eligible choice.bin ∧ (query.rule = .bestComplete ∨ choice.bin ∉ s.other) ∧
      choice.target = query.target choice.bin ∧ choice.rule = query.rule := by
  obtain ⟨query, member, selected⟩ := dispatch_member found
  obtain ⟨_, eligible, target, rule⟩ := runQuery_spec ε s.raw x (maskQuery s query) choice selected
  exact ⟨query, member, eligible.1, eligible.2.1, target, rule⟩

theorem advance_cases {m : ℕ} {ε x : ℝ} {s t : State m}
    (step : advance ε s x = some t) :
    (∃ choice, dispatch ε s x = some choice ∧ t = prescribed ε s x choice) ∨
      (dispatch ε s x = none ∧ ∃ b, lastResort ε s.raw x = some b ∧ t = fallback ε s x b) := by
  unfold advance at step
  cases found : dispatch ε s x with
  | some choice =>
    simp only [found, Option.some.injEq] at step
    exact Or.inl ⟨choice, rfl, step.symm⟩
  | none =>
    simp only [found] at step
    cases selected : lastResort ε s.raw x with
    | none => simp [selected] at step
    | some b =>
      simp only [selected, Option.map_some, Option.some.injEq] at step
      exact Or.inr ⟨rfl, b, rfl, step.symm⟩

theorem advance_physical {m : ℕ} {ε x : ℝ} {s t : State m}
    (step : advance ε s x = some t) :
    ∃ b, s.raw.tag b ≠ .frozen ∧ s.raw.assigned b + x ≤ 18 - 2 * ε ∧
      t.raw.physical = Function.update s.raw.physical b (x :: s.raw.physical b) := by
  rcases advance_cases step with ⟨choice, found, rfl⟩ | ⟨_, b, found, rfl⟩
  · refine ⟨choice.bin, (dispatch_safe found).1, (dispatch_safe found).2, ?_⟩
    exact postprocess_physical ε (put s.raw choice.bin x choice.target) choice
  · exact ⟨b, (lastResort_safe ε s.raw x b found).1, (lastResort_safe ε s.raw x b found).2, rfl⟩

theorem advance_physical_run {m : ℕ} {ε x : ℝ} {s t : State m}
    (account : AccountInvariant s.raw) (nonneg : 0 ≤ x) (step : advance ε s x = some t) :
    PackingRun (fun _ => 18 - 2 * ε) s.raw.physical [x] t.raw.physical := by
  obtain ⟨b, active, fits, physical⟩ := advance_physical step
  rw [physical]
  exact .cons b x nonneg (by linarith [account.2.2 b active]) (.nil _)

theorem fallback_bestFit {m : ℕ} {ε x : ℝ} {s : State m} {b : Fin m}
    (found : lastResort ε s.raw x = some b) (a : Fin m)
    (active : s.raw.tag a ≠ .frozen) (fits : s.raw.assigned a + x ≤ 18 - 2 * ε) :
    s.raw.assigned a ≤ s.raw.assigned b :=
  (bestAccept_some s.raw.assigned _ (allBins s.raw) b found).2.2 a (allBins_mem s.raw a) ⟨active, fits⟩

inductive Run {m : ℕ} (ε : ℝ) : State m → List ℝ → State m → Prop
  | nil (s : State m) : Run ε s [] s
  | cons {s next t : State m} {x : ℝ} {rest : List ℝ}
      (step : advance ε s x = some next) (later : Run ε next rest t) : Run ε s (x :: rest) t

end BinStretching.Starting.Fallback
