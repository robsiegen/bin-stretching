module

public import BinStretching.FillUpBinSelection
public import BinStretching.RuleOnePhysicalOpening

/-! # The deterministic fill-up dispatcher

Searches use physical loads. A stage-change decision consumes no input:
the same item is classified again in the new stage. Exhaustion is exposed
as a separate outcome, to be ruled out by the paper's final argument.
-/

@[expose] public section

namespace BinStretching.FillUpPolicy

open RuleOne RuleOne.Controller

noncomputable def nextGroup (ρ : ℝ) (s : GroupSchedule.State) : GroupSchedule.State := by
  classical
  exact match s.phase with
  | .outside => ⟨s.special, s.outside + 1, .special⟩
  | .special => if (s.special : ℝ) + 1 ≤ ρ * (s.outside : ℝ)
      then ⟨s.special + 1, s.outside, .special⟩
      else ⟨s.special + 1, s.outside, .outside⟩

theorem nextGroup_step (ρ : ℝ) (s : GroupSchedule.State) : GroupSchedule.Step ρ s (nextGroup ρ s) := by
  classical
  rcases s with ⟨d, j, phase⟩
  cases phase
  · unfold nextGroup
    split_ifs with h
    · exact GroupSchedule.Step.special d j h
    · exact GroupSchedule.Step.toOutside d j (lt_of_not_ge h)
  · exact GroupSchedule.Step.toSpecial d j

inductive Action (m : ℕ) where
  | removed (bin : Fin m)
  | ffPack (kind : FFKind) (position : ℕ) (bin : Fin m)
  | ffOpen (kind : FFKind) (bin : Fin m)
  | hardPack (kind : HardKind) (bin : Fin m)
  | hardStart (kind : HardKind) (bin : Fin m)
  | hardAdvance (kind : HardKind) (next : GroupSchedule.State) (bin : Fin m)
  | large (bin : Fin m)
  | immediate (bin : Fin m)
  | stageTwo | stageThree | stageFour
  | update | finishFunding
  | exhausted | missingSpecial | missingEligible

def fits {m : ℕ} (initial capacity : Fin m → ℝ) (packing : CreditedPacking.State m)
    (x : ℝ) (bin : Fin m) : Prop := initial bin + (packing.bins bin).sum + x ≤ capacity bin

noncomputable def removedSearch {m : ℕ} (initial capacity : Fin m → ℝ)
    (physical : PhysicalPool.State m) (firstUse : List (Fin m)) (x : ℝ) : Option (Fin m) := by
  classical
  exact (first ((Finset.univ : Finset (Fin firstUse.length)).filter fun i =>
    firstUse.get i ∉ physical.pool.unused ∧ fits initial capacity physical.packing x (firstUse.get i))).map firstUse.get

noncomputable def ffSearch {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (s : State m ε ignored) (kind : FFKind) (x : ℝ) :
    Option (Fin (s.layout.methods.ff kind).state.opened) := by
  classical
  exact first (Finset.univ.filter fun i =>
    fits initial capacity s.base.physical.packing x ((s.layout.ffBinding kind).address i))

def stageRank : FillUpStages.Stage → ℕ
  | .one => 0 | .two => 1 | .three => 2 | .four => 3

def nextStage {m : ℕ} : FillUpStages.Stage → Action m
  | .one => .stageTwo | .two => .stageThree | .three => .stageFour | .four => .exhausted

noncomputable def chooseSpecial {m : ℕ} (pool : BinPool.State m)
    (accept : Fin m → Action m) : Action m :=
  match first (special pool) with
  | some b => accept b
  | none => .missingSpecial

noncomputable def chooseOutside {m : ℕ} (classes : Classes m) (ε : ℝ)
    (stage : FillUpStages.Stage) (pool : BinPool.State m) (useLow : Bool)
    (accept : Fin m → Action m) : Action m :=
  if useLow = true ∧ stage ≠ .four then
    match last (classes.low ε stage pool) with
    | some b => accept b
    | none => nextStage stage
  else
    match first (classes.emptyOutside pool) with
    | some b => accept b
    | none => .exhausted

noncomputable def openFF {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) (kind : FFKind) : Action m :=
  match kind with
  | .easy => match classes.chooseEasy s.base.physical.pool with
      | some b => .ffOpen .easy b
      | none => .missingEligible
  | .quarterMinus =>
      if (s.layout.methods.ff .quarterMinus).state.opened % 4 = 3 then
        chooseOutside classes ε s.base.table.stage s.base.physical.pool true (.ffOpen .quarterMinus)
      else chooseSpecial s.base.physical.pool (.ffOpen .quarterMinus)
  | _ => chooseSpecial s.base.physical.pool (.ffOpen kind)

noncomputable def chooseHard {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) (kind : HardKind)
    (phase : GroupSchedule.Phase) (accept : Fin m → Action m) : Action m :=
  if phase = .special then chooseSpecial s.base.physical.pool accept
  else chooseOutside classes ε s.base.table.stage s.base.physical.pool (kind == .largeMinus) accept


noncomputable def hardDispatch {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (classes : Classes m) (s : State m ε ignored) (kind : HardKind) : Action m :=
  match first (s.base.table.active kind.tableKind) with
  | none => chooseSpecial s.base.physical.pool (.hardStart kind)
  | some b =>
      if (s.layout.methods.hard kind).state.active.length <
          kind.quota (s.layout.methods.hard kind).state.schedule.phase then .hardPack kind b
      else
        let next := nextGroup (kind.ratio ε (s.layout.methods.hard kind).β)
          (s.layout.methods.hard kind).state.schedule
        chooseHard classes s kind next.phase (.hardAdvance kind next)

noncomputable def ownDispatch {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (kind : ItemKind) (x : ℝ) : Action m :=
  match kind.ff with
  | some ff => match ffSearch initial capacity s ff x with
      | some i => .ffPack ff i.val ((s.layout.ffBinding ff).address i)
      | none => openFF classes s ff
  | none => match kind.hard s.base.table.stage with
      | some hard => hardDispatch classes s hard
      | none => match kind with
          | .large => if s.funding.available.card < 3 then .stageTwo
              else chooseSpecial s.base.physical.pool Action.large
          | .big => chooseSpecial s.base.physical.pool Action.immediate
          | .top => match classes.chooseEasy s.base.physical.pool with
              | some b => .immediate b
              | none => .missingEligible
          | _ => .missingEligible

/-- Choose the next logical fill-up action from the current state and
current arrival. This can be a stage change before the item is packed.
When required by its item class, the search of removed bins comes before
the class's own method. `firstUse` supplies the recorded bin order. This
function selects an action; the certified execution performs its physical
effect and the associated promotion update. -/
noncomputable def dispatch {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (classes : Classes m) (s : State m ε ignored)
    (firstUse : List (Fin m)) (x : ℝ) : Action m :=
  if s.base.table.stage = .one ∧ s.funding.available = ∅ then .stageTwo
  else
    let kind := classify ε (beta ε classes.betaInitial s.base.table.stage) s.base.table.stage x
    if kind.triesRemoved then
      match removedSearch initial capacity s.base.physical firstUse x with
      | some b => .removed b
      | none => ownDispatch initial capacity classes s kind x
    else ownDispatch initial capacity classes s kind x

theorem ffSearch_spec {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (s : State m ε ignored) (kind : FFKind) (x : ℝ)
    (j : Fin (s.layout.methods.ff kind).state.opened)
    (found : ffSearch initial capacity s kind x = some j) :
    fits initial capacity s.base.physical.packing x ((s.layout.ffBinding kind).address j) ∧
      ∀ i, i < j → ¬fits initial capacity s.base.physical.packing x ((s.layout.ffBinding kind).address i) := by
  classical
  obtain ⟨member, least⟩ := (first_spec _ _).mp found
  refine ⟨(Finset.mem_filter.mp member).2, ?_⟩
  intro i hi fit
  exact (not_le_of_gt hi) (least i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fit⟩))

theorem ffSearch_none {m : ℕ} {ε : ℝ} {ignored : Fin m → ℝ}
    (initial capacity : Fin m → ℝ) (s : State m ε ignored) (kind : FFKind) (x : ℝ)
    (missing : ffSearch initial capacity s kind x = none) :
    ∀ i, capacity ((s.layout.ffBinding kind).address i) <
      initial ((s.layout.ffBinding kind).address i) +
        (s.base.physical.packing.bins ((s.layout.ffBinding kind).address i)).sum + x := by
  classical
  have empty := (first_none _).mp missing
  intro i
  apply lt_of_not_ge
  intro fit
  have member : i ∈ Finset.univ.filter (fun i =>
      fits initial capacity s.base.physical.packing x ((s.layout.ffBinding kind).address i)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fit⟩
  rw [empty] at member
  exact Finset.notMem_empty _ member

end BinStretching.FillUpPolicy
