module

public import BinStretching.FillUpAvailability

/-!
# Open-bin table and stage-change exceptions

Big and top bins are removed immediately and have no entry in this table.
The first small range keeps two entries. Every other active type keeps one.
Stage 1 has unsplit quarter and large types; later stages replace those
entries by the four split types. A stage transition clears its prescribed
entries before a later opening can occur.

This is the open-bin bookkeeping component. Its connections to physical
unused bins and type-specific packing runs are proved in the controller.
-/

@[expose] public section

namespace BinStretching.FillUpStages

open scoped BigOperators

inductive Stage where
  | one | two | three | four
  deriving DecidableEq

inductive Kind where
  | firstSmall | secondSmall | easy | quarter | large
  | quarterMinus | quarterPlus | largeMinus | largePlus
  deriving DecidableEq

instance : Fintype Kind where
  elems := {.firstSmall, .secondSmall, .easy, .quarter, .large,
    .quarterMinus, .quarterPlus, .largeMinus, .largePlus}
  complete := by intro kind; cases kind <;> simp

def activeQuota (stage : Stage) : Kind → ℕ
  | .firstSmall => 2
  | .secondSmall | .easy => 1
  | .quarter | .large => if stage = .one then 1 else 0
  | .quarterMinus | .quarterPlus | .largeMinus | .largePlus => if stage = .one then 0 else 1

def forcedLimit : Stage → ℕ
  | .one => 0
  | .two => 2
  | .three | .four => 3

def forcedOutsideLimit : Stage → ℕ
  | .one | .two => 0
  | .three | .four => 1

structure State (ι : Type*) where
  stage : Stage
  active : Kind → Finset ι
  forced : Finset ι
  forcedOutside : Finset ι

inductive Step {ι : Type*} [DecidableEq ι] : State ι → State ι → Prop
  | openBin (s : State ι) (kind : Kind) (bin : ι) (next : Finset ι)
      (contains : bin ∈ next) (kept : next ⊆ insert bin (s.active kind))
      (quota : next.card ≤ activeQuota s.stage kind) :
      Step s { s with active := Function.update s.active kind next }
  | stageTwo (active : Kind → Finset ι) (forced forcedOutside : Finset ι) :
      Step ⟨.one, active, forced, forcedOutside⟩
        ⟨.two, Function.update (Function.update active .quarter ∅) .large ∅,
          (forced ∪ active .quarter) ∪ active .large, forcedOutside⟩
  | stageThree (active : Kind → Finset ι) (forced forcedOutside outside : Finset ι)
      (houtside : outside ⊆ active .largePlus) :
      Step ⟨.two, active, forced, forcedOutside⟩
        ⟨.three, Function.update active .largePlus ∅,
          forced ∪ active .largePlus, forcedOutside ∪ outside⟩
  | stageFour (active : Kind → Finset ι) (forced forcedOutside : Finset ι) :
      Step ⟨.three, active, forced, forcedOutside⟩ ⟨.four, active, forced, forcedOutside⟩

inductive Reachable {ι : Type*} [DecidableEq ι] : State ι → Prop
  | initial : Reachable ⟨.one, fun _ => ∅, ∅, ∅⟩
  | step {s t} : Reachable s → Step s t → Reachable t

def Balanced {ι : Type*} (s : State ι) : Prop :=
  (∀ kind, (s.active kind).card ≤ activeQuota s.stage kind) ∧
    s.forced.card ≤ forcedLimit s.stage ∧
    s.forcedOutside.card ≤ forcedOutsideLimit s.stage

theorem Step.preserves {ι : Type*} [DecidableEq ι] {s t : State ι}
    (h : Step s t) (hb : Balanced s) : Balanced t := by
  rcases hb with ⟨hb, hf, ho⟩
  cases h with
  | openBin s kind bin next hc hk hq =>
    refine ⟨?_, hf, ho⟩
    intro k
    by_cases he : k = kind
    · subst k
      simpa using hq
    · simpa only [Function.update_of_ne he] using hb k
  | stageTwo active forced forcedOutside =>
    refine ⟨?_, ?_, ho⟩
    · intro kind
      by_cases hq : kind = .quarter
      · subst kind
        simp [activeQuota]
      by_cases hl : kind = .large
      · subst kind
        simp [activeQuota]
      have hquota : activeQuota .one kind ≤ activeQuota .two kind := by
        cases kind <;> simp_all [activeQuota]
      simpa only [Function.update_of_ne hl, Function.update_of_ne hq] using
        (hb kind).trans hquota
    · have hq := hb Kind.quarter
      have hl := hb Kind.large
      have hu₁ := Finset.card_union_le forced (active .quarter)
      have hu₂ := Finset.card_union_le (forced ∪ active .quarter) (active .large)
      change (active .quarter).card ≤ 1 at hq
      change (active .large).card ≤ 1 at hl
      change forced.card ≤ 0 at hf
      change ((forced ∪ active .quarter) ∪ active .large).card ≤ 2
      omega
  | stageThree active forced forcedOutside outside hs =>
    refine ⟨?_, ?_, ?_⟩
    · intro kind
      have hk := hb kind
      cases kind <;> simp [activeQuota] at hk ⊢ <;> omega
    · have hl := hb Kind.largePlus
      have hu := Finset.card_union_le forced (active .largePlus)
      change (active .largePlus).card ≤ 1 at hl
      change forced.card ≤ 2 at hf
      change (forced ∪ active .largePlus).card ≤ 3
      omega
    · have hl := hb Kind.largePlus
      have hc := Finset.card_le_card hs
      have hu := Finset.card_union_le forcedOutside outside
      change (active .largePlus).card ≤ 1 at hl
      change forcedOutside.card ≤ 0 at ho
      change (forcedOutside ∪ outside).card ≤ 1
      omega
  | stageFour active forced forcedOutside =>
    refine ⟨?_, hf, ho⟩
    intro kind
    have hk := hb kind
    cases kind <;> simpa [activeQuota] using hk

theorem Reachable.balanced {ι : Type*} [DecidableEq ι] {s : State ι}
    (h : Reachable s) : Balanced s := by
  induction h with
  | initial => simp [Balanced, forcedLimit, forcedOutsideLimit]
  | step _ hs ih => exact hs.preserves ih

theorem activeQuota_total (stage : Stage) : (∑ kind, activeQuota stage kind) ≤ 8 := by
  cases stage <;> decide

def outsideKinds : Finset Kind :=
  {.easy, .quarterMinus, .quarterPlus, .largeMinus, .largePlus}

theorem outsideQuota_total (stage : Stage) :
    (∑ kind ∈ outsideKinds, activeQuota stage kind) ≤ 5 := by
  cases stage <;> decide

/-- The table itself enforces the bound of eight half-full bins. No
assumption about the total number of entries is used. -/
theorem Reachable.half_full_bound {ι : Type*} [DecidableEq ι] {s : State ι}
    (h : Reachable s) : (Finset.univ.biUnion s.active).card ≤ 8 := by
  have hb := h.balanced
  calc
    _ ≤ ∑ kind, (s.active kind).card := Finset.card_biUnion_le
    _ ≤ ∑ kind, activeQuota s.stage kind := Finset.sum_le_sum (fun kind _ => hb.1 kind)
    _ ≤ 8 := activeQuota_total s.stage

theorem Reachable.stage_exceptions {ι : Type*} [DecidableEq ι] {s : State ι}
    (h : Reachable s) : s.forced.card ≤ 3 ∧ s.forcedOutside.card ≤ 1 := by
  have hb := h.balanced
  have hf : forcedLimit s.stage ≤ 3 := by cases s.stage <;> decide
  have ho : forcedOutsideLimit s.stage ≤ 1 := by cases s.stage <;> decide
  exact ⟨hb.2.1.trans hf, hb.2.2.trans ho⟩

/-- Only these five types can leave a half-full bin outside the special
set. Immediate top removals require no table entry. -/
theorem Reachable.outside_half_bound {ι : Type*} [DecidableEq ι] {s : State ι}
    (h : Reachable s) : (outsideKinds.biUnion s.active).card ≤ 5 := by
  have hb := h.balanced
  calc
    _ ≤ ∑ kind ∈ outsideKinds, (s.active kind).card := Finset.card_biUnion_le
    _ ≤ ∑ kind ∈ outsideKinds, activeQuota s.stage kind :=
      Finset.sum_le_sum (fun kind _ => hb.1 kind)
    _ ≤ 5 := outsideQuota_total s.stage

end BinStretching.FillUpStages
