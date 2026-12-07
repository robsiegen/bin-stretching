module

public import BinStretching.StartingSearch
public import BinStretching.StartingWeights

/-! # The prescribed starting-phase routing order

Step 1 precedes the type-specific Step 2. A query contains its search
method, eligibility condition and resulting class. Matching and virtual
swapping are subsequent operations and are kept separate from this search.
-/

@[expose] public section

namespace BinStretching.Starting

attribute [local instance] Classical.propDecidable

inductive Rule
  | quarterBigPriority | complete | quarterTwoComplete | quarterOneComplete | halfQuarterComplete | bestComplete
  | smallExisting | smallBare | smallEmpty | quarterPair | quarterBare | quarterEmpty
  | niceTriple | nicePair | niceEmpty | halfExisting | halfLarge | halfEmpty | largeEmpty
  deriving DecidableEq, Repr

structure Choice (m : ℕ) where
  bin : Fin m
  target : Tag
  rule : Rule

structure Query (m : ℕ) where
  rule : Rule
  best : Bool := false
  eligible : Fin m → Prop
  target : Fin m → Tag

def Safe {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (choice : Choice m) : Prop :=
  s.tag choice.bin ≠ .frozen ∧ s.assigned choice.bin + x ≤ 18 - 2 * ε

def accepted {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (query : Query m) (b : Fin m) : Prop :=
  query.eligible b ∧ s.tag b ≠ .frozen ∧ s.assigned b + x ≤ 18 - 2 * ε

noncomputable def runQuery {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (query : Query m) : Option (Choice m) :=
  let chosen := if query.best then bestAccept s.assigned (accepted ε s x query) (allBins s)
    else firstAccept (accepted ε s x query) (allBins s)
  chosen.map fun b => ⟨b, query.target b, query.rule⟩

noncomputable def runQueries {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) : List (Query m) → Option (Choice m)
  | [] => none
  | query :: rest => (runQuery ε s x query).orElse fun _ => runQueries ε s x rest

theorem runQuery_spec {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (query : Query m) (choice : Choice m)
    (found : runQuery ε s x query = some choice) :
    Safe ε s x choice ∧ query.eligible choice.bin ∧ choice.target = query.target choice.bin ∧ choice.rule = query.rule := by
  unfold runQuery at found
  split_ifs at found with best
  · cases h : bestAccept s.assigned (accepted ε s x query) (allBins s) with
    | none => simp [h] at found
    | some b =>
      simp only [h, Option.map_some, Option.some.injEq] at found
      subst choice
      have valid := (bestAccept_some s.assigned (accepted ε s x query) (allBins s) b h).2.1
      exact ⟨valid.2, valid.1, rfl, rfl⟩
  · cases h : firstAccept (accepted ε s x query) (allBins s) with
    | none => simp [h] at found
    | some b =>
      simp only [h, Option.map_some, Option.some.injEq] at found
      subst choice
      have valid := (firstAccept_member (accepted ε s x query) (allBins s) b h).2
      exact ⟨valid.2, valid.1, rfl, rfl⟩

theorem runQuery_none {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (query : Query m) :
    runQuery ε s x query = none ↔ ∀ b, ¬accepted ε s x query b := by
  unfold runQuery
  split_ifs
  · rw [Option.map_eq_none_iff, bestAccept_none]
    exact ⟨fun h b => h b (allBins_mem s b), fun h b _ => h b⟩
  · rw [Option.map_eq_none_iff, firstAccept_none]
    exact ⟨fun h b => h b (allBins_mem s b), fun h b _ => h b⟩

theorem runQueries_safe {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (queries : List (Query m))
    (choice : Choice m) (found : runQueries ε s x queries = some choice) : Safe ε s x choice := by
  induction queries with
  | nil => simp [runQueries] at found
  | cons query rest ih =>
    simp only [runQueries] at found
    cases h : runQuery ε s x query with
    | none => simp only [h, Option.orElse_none] at found; exact ih found
    | some c =>
      simp only [h, Option.orElse_some, Option.some.injEq] at found
      subst c
      exact (runQuery_spec ε s x query choice h).1

theorem runQueries_prefix {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (queries : List (Query m))
    (choice : Choice m) (found : runQueries ε s x queries = some choice) :
    ∃ before query after, queries = before ++ query :: after ∧
      (∀ earlier ∈ before, runQuery ε s x earlier = none) ∧ runQuery ε s x query = some choice := by
  induction queries with
  | nil => simp [runQueries] at found
  | cons query rest ih =>
    simp only [runQueries] at found
    cases h : runQuery ε s x query with
    | none =>
      simp only [h, Option.orElse_none] at found
      obtain ⟨before, selected, after, eq, rejected, chosen⟩ := ih found
      refine ⟨query :: before, selected, after, by simp [eq], ?_, chosen⟩
      intro earlier member
      rcases List.mem_cons.mp member with rfl | old
      · exact h
      · exact rejected earlier old
    | some c =>
      simp only [h, Option.orElse_some, Option.some.injEq] at found
      subst c
      exact ⟨[], query, rest, rfl, by simp, h⟩

noncomputable def smallPart (ε : ℝ) (xs : List ℝ) : List ℝ :=
  xs.filter fun x => decide (ItemKind.small.Range ε x)

def completionTarget (kind : ItemKind) : Tag → Tag
  | .quarterOne => if kind = .big then .quarterBig else .quarterOneFive
  | .quarterTwo => .quarterTwoFive
  | .halfQuarter | .quarterBig => .quarterOneFive
  | _ => .complete

def canComplete {m : ℕ} (ε : ℝ) (s : State m) (kind : ItemKind) (x : ℝ) (b : Fin m) : Prop :=
  niceAllowed (s.tag b) kind = true ∧ (s.tag b).completeBin = false ∧
    LargeComplete ε (x :: s.virtual b) ∧ (s.tag b = .quarterBig → 0 < topWeight ε x)

noncomputable def stepOneQueries {m : ℕ} (ε : ℝ) (s : State m) (kind : ItemKind) (x : ℝ) : List (Query m) :=
  [⟨.quarterBigPriority, false, fun b => kind ≠ .small ∧ s.tag b = .quarterBig, fun _ => .quarterOneFive⟩,
   ⟨.complete, false, fun b => (s.tag b).availableComplete, s.tag⟩,
   ⟨.quarterTwoComplete, false, fun b => s.tag b = .quarterTwo ∧ canComplete ε s kind x b, fun _ => .quarterTwoFive⟩,
   ⟨.quarterOneComplete, false, fun b => s.tag b = .quarterOne ∧ canComplete ε s kind x b, fun b => completionTarget kind (s.tag b)⟩,
   ⟨.halfQuarterComplete, false, fun b => s.tag b = .halfQuarter ∧ canComplete ε s kind x b, fun _ => .quarterOneFive⟩,
   ⟨.bestComplete, true, fun b => canComplete ε s kind x b ∧ ¬(kind = .half ∧ s.tag b = .large), fun b => completionTarget kind (s.tag b)⟩]

noncomputable def stepTwoQueries {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) : ItemKind → List (Query m)
  | .small =>
    [⟨.smallExisting, false, fun b => (s.tag b = .small ∨ s.tag b = .halfSmall) ∧ (smallPart ε (s.virtual b)).sum + x ≤ 6 - 6 * ε,
      fun b => if s.tag b = .halfSmall then .halfSmall else .small⟩,
     ⟨.smallBare, false, fun b => s.tag b = .halfBare, fun _ => .halfSmall⟩,
     ⟨.smallEmpty, false, fun b => s.tag b = .empty, fun _ => .small⟩]
  | .quarter =>
    if 2 * (quarterCounts s.tag).q2 + 15 ≤ (quarterCounts s.tag).q1 + (quarterCounts s.tag).halfQ then
      [⟨.quarterPair, false, fun b => s.tag b = .quarterOne, fun _ => .quarterTwo⟩]
    else
      [⟨.quarterBare, false, fun b => s.tag b = .halfBare, fun _ => .halfQuarter⟩,
       ⟨.quarterEmpty, false, fun b => s.tag b = .empty, fun _ => .quarterOne⟩]
  | .nice =>
    [⟨.niceTriple, false, fun b => s.tag b = .niceTwo, fun _ => .niceThree⟩,
     ⟨.nicePair, false, fun b => tagCount s.tag .niceOne = 2 ∧ s.tag b = .niceOne, fun _ => .niceTwo⟩,
     ⟨.niceEmpty, false, fun b => s.tag b = .empty, fun _ => .niceOne⟩]
  | .half =>
    [⟨.halfExisting, true, fun b => s.tag b = .small ∨ s.tag b = .quarterOne,
      fun b => if s.tag b = .quarterOne then .halfQuarter else .halfSmall⟩,
     ⟨.halfLarge, false, fun b => s.tag b = .large, fun _ => .complete⟩,
     ⟨.halfEmpty, false, fun b => s.tag b = .empty, fun _ => .halfBare⟩]
  | .large => [⟨.largeEmpty, false, fun b => s.tag b = .empty, fun _ => .large⟩]
  | .big | .top => []

/-- Choose the first successful query in the prescribed priority order:
all Step-1 queries, then all Step-2 queries for the current item class.
Each query specifies its eligible bins, selection rule and target class.
`none` means this dispatcher found no prescribed placement. The separate
`lastResort` definition below is not an implicit branch of this dispatcher. -/
noncomputable def dispatch {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) : Option (Choice m) :=
  runQueries ε s x (stepOneQueries ε s (classify ε x) x ++ stepTwoQueries ε s x (classify ε x))

noncomputable def lastResort {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) : Option (Fin m) :=
  bestAccept s.assigned (fun b => s.tag b ≠ .frozen ∧ s.assigned b + x ≤ 18 - 2 * ε) (allBins s)

theorem dispatch_safe {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (choice : Choice m)
    (selected : dispatch ε s x = some choice) : Safe ε s x choice :=
  runQueries_safe ε s x _ choice selected

theorem lastResort_safe {m : ℕ} (ε : ℝ) (s : State m) (x : ℝ) (b : Fin m)
    (selected : lastResort ε s x = some b) : s.tag b ≠ .frozen ∧ s.assigned b + x ≤ 18 - 2 * ε :=
  (bestAccept_some s.assigned _ (allBins s) b selected).2.1

end BinStretching.Starting
