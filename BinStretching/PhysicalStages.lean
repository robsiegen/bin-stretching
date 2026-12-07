module

public import BinStretching.TrackedBins
public import BinStretching.RemovalClassification

/-!
# Realizing the three stage changes on physical bins

The first change removes the current quarter and large bins, both special.
The second removes the current large-plus bin and records its actual
outside classification. The last change preserves all physical contents.
-/

@[expose] public section

namespace BinStretching.FillUpStages

def toTwo {ι : Type*} [DecidableEq ι] (s : State ι) : State ι :=
  ⟨.two, clearActive s.active {.quarter, .large},
    (s.forced ∪ s.active .quarter) ∪ s.active .large, s.forcedOutside⟩

def toThree {ι : Type*} [DecidableEq ι] (s : State ι) (special : Finset ι) : State ι :=
  ⟨.three, clearActive s.active {.largePlus}, s.forced ∪ s.active .largePlus,
    s.forcedOutside ∪ (s.active .largePlus \ special)⟩

def toFour {ι : Type*} (s : State ι) : State ι := {s with stage := .four}

theorem clear_two {ι : Type*} [DecidableEq ι] (active : Kind → Finset ι) :
    clearActive active {.quarter, .large} = Function.update (Function.update active .quarter ∅) .large ∅ := by
  funext k
  cases k <;> simp [clearActive]

theorem clear_three {ι : Type*} [DecidableEq ι] (active : Kind → Finset ι) :
    clearActive active {.largePlus} = Function.update active .largePlus ∅ := by
  funext k
  cases k <;> simp [clearActive]

theorem toTwo_step {ι : Type*} [DecidableEq ι] (s : State ι) (hs : s.stage = .one) : Step s (toTwo s) := by
  rcases s with ⟨stage, active, forced, outside⟩
  cases hs
  simpa only [toTwo, clear_two] using Step.stageTwo active forced outside

theorem toThree_step {ι : Type*} [DecidableEq ι] (s : State ι) (special : Finset ι)
    (hs : s.stage = .two) : Step s (toThree s special) := by
  rcases s with ⟨stage, active, forced, outside⟩
  cases hs
  simpa only [toThree, clear_three] using
    Step.stageThree active forced outside (active .largePlus \ special) Finset.sdiff_subset

theorem toFour_step {ι : Type*} [DecidableEq ι] (s : State ι) (hs : s.stage = .three) : Step s (toFour s) := by
  rcases s with ⟨stage, active, forced, outside⟩
  cases hs
  exact Step.stageFour active forced outside

end BinStretching.FillUpStages

namespace BinStretching.PhysicalPool

open FillUpStages

theorem Tracks.stage_two_exists {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ}
    {unused special : Finset (Fin m)} {xs : List ℝ}
    (h : Tracks table s) (hr : Run initial capacity ignored initialΦ unused special xs s)
    (ht : FillUpStages.Reachable table) (stage : table.stage = .one) :
    ∃ pool, Run initial capacity ignored initialΦ unused special xs ⟨s.packing, pool⟩ ∧
      FillUpStages.Reachable (toTwo table) ∧ Tracks (toTwo table) ⟨s.packing, pool⟩ ∧
      BinPool.RemovalBatch (table.active .quarter ∪ table.active .large) s.pool pool ∧
      pool.closedOutside = s.pool.closedOutside := by
  obtain ⟨pool, hp, hn, htrack, hb⟩ :=
    h.clear_exists hr ht {.quarter, .large} (toTwo_step table stage) rfl
  have he : ({Kind.quarter, Kind.large} : Finset Kind).biUnion table.active =
      table.active .quarter ∪ table.active .large := by
    ext i
    simp
  rw [he] at hb
  refine ⟨pool, hp, hn, htrack, hb, hb.outside_unchanged ?_⟩
  intro i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · exact h.inside .quarter (by decide) hi
  · exact h.inside .large (by decide) hi

theorem Tracks.stage_three_exists {m : ℕ} {table : FillUpStages.State (Fin m)} {s : State m}
    {initial capacity ignored : Fin m → ℝ} {initialΦ : ℝ}
    {unused special : Finset (Fin m)} {xs : List ℝ}
    (h : Tracks table s) (hr : Run initial capacity ignored initialΦ unused special xs s)
    (ht : FillUpStages.Reachable table) (stage : table.stage = .two) :
    ∃ pool, Run initial capacity ignored initialΦ unused special xs ⟨s.packing, pool⟩ ∧
      FillUpStages.Reachable (toThree table s.pool.special) ∧
      Tracks (toThree table s.pool.special) ⟨s.packing, pool⟩ ∧
      BinPool.RemovalBatch (table.active .largePlus) s.pool pool ∧
      pool.closedOutside = s.pool.closedOutside ∪ (table.active .largePlus \ s.pool.special) := by
  obtain ⟨pool, hp, hn, htrack, hb⟩ :=
    h.clear_exists hr ht {.largePlus} (toThree_step table s.pool.special stage) rfl
  have he : ({Kind.largePlus} : Finset Kind).biUnion table.active = table.active .largePlus := by
    ext i
    simp
  rw [he] at hb
  exact ⟨pool, hp, hn, htrack, hb, hb.outside⟩


end BinStretching.PhysicalPool
