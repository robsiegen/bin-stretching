import BinStretching

/-! Equivalence with explicit certificate records.
Each equivalence drops only a redundant proof and reconstructs it from the
stored history/trace. Both round trips are checked by Lean. The observable
data fields are unchanged definitionally.
-/

namespace CertificateChecks
namespace FillUp
open BinStretching BinStretching.FillUpPolicy BinStretching.RuleOne BinStretching.RuleOne.Controller

structure ExplicitPrepared {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε β₀ : ℝ)
    (unused special sources : Finset (Fin m)) (xs : List ℝ) where
  state : State m ε ignored
  run : PhysicalMethodRun initial capacity ignored initialΦ ε unused special sources xs state
  parameters : Parameters β₀ state
  ordered : OrderedFF state
  hardReady : HardReady initial capacity β₀ state
  firstUse : List (Fin m)
  history : UseHistory initial capacity ignored initialΦ ε unused special sources xs state firstUse

def preparedEquiv {m : ℕ} (initial capacity ignored : Fin m → ℝ) (initialΦ ε β₀ : ℝ)
    (unused special sources : Finset (Fin m)) (xs : List ℝ) :
    ExplicitPrepared initial capacity ignored initialΦ ε β₀ unused special sources xs ≃
      Prepared initial capacity ignored initialΦ ε β₀ unused special sources xs where
  toFun r := ⟨r.state, r.parameters, r.ordered, r.hardReady, r.firstUse, r.history⟩
  invFun r := ⟨r.state, r.run, r.parameters, r.ordered, r.hardReady, r.firstUse, r.history⟩
  left_inv r := by cases r; rfl
  right_inv r := by cases r; rfl

example {m : ℕ} {initial capacity ignored : Fin m → ℝ} {initialΦ ε β₀ : ℝ}
    {unused special sources : Finset (Fin m)} {xs : List ℝ}
    (r : ExplicitPrepared initial capacity ignored initialΦ ε β₀ unused special sources xs) :
    (preparedEquiv initial capacity ignored initialΦ ε β₀ unused special sources xs r).state = r.state ∧
      (preparedEquiv initial capacity ignored initialΦ ε β₀ unused special sources xs r).firstUse = r.firstUse :=
  ⟨rfl, rfl⟩

end FillUp
namespace Starting
open BinStretching BinStretching.Starting

structure ExplicitReady {m : ℕ} (ε : ℝ) (xs : List ℝ) (s : State m) : Prop where
  physical : PhysicalInvariant ε xs s
  account : AccountInvariant s
  items : ItemInvariant xs s
  order : OrderInvariant s
  contents : ContentsInvariant ε s
  upper : VirtualUpper s

theorem ready_iff {m : ℕ} {ε : ℝ} {xs : List ℝ} {s : State m} :
    ExplicitReady ε xs s ↔ Ready ε xs s := by
  constructor
  · intro r
    exact ⟨⟨r.physical.1, r.physical.2.1⟩, r.account, r.items, r.order, r.contents, r.upper⟩
  · intro r
    exact ⟨r.physical, r.account, r.items, r.order, r.contents, r.upper⟩

structure ExplicitResult (m : ℕ) (ε : ℝ) (input : List ℝ) where
  consumed : List ℝ
  remaining : List ℝ
  final : State m
  inputSplit : input = consumed ++ remaining
  trace : Trace ε (initial m) consumed final
  history : HistoryInvariant ε consumed.reverse final
  exactBins : ExactBins final
  terminal : remaining = [] ∨ Trigger ε final ∨ ¬∃ b, final.tag b = .empty

def startingResultEquiv (m : ℕ) (ε : ℝ) (input : List ℝ) :
    ExplicitResult m ε input ≃ Result m ε input where
  toFun r := ⟨r.consumed, r.remaining, r.final, r.inputSplit, r.trace, r.history, r.terminal⟩
  invFun r := ⟨r.consumed, r.remaining, r.final, r.inputSplit, r.trace, r.history, r.exactBins, r.terminal⟩
  left_inv r := by cases r; rfl
  right_inv r := by cases r; rfl

example {m : ℕ} {ε : ℝ} {input : List ℝ} (r : ExplicitResult m ε input) :
    (startingResultEquiv m ε input r).consumed = r.consumed ∧
      (startingResultEquiv m ε input r).remaining = r.remaining ∧
      (startingResultEquiv m ε input r).final = r.final := ⟨rfl, rfl, rfl⟩

structure ExplicitCheckpoint (m : ℕ) (ε : ℝ) (input : List ℝ) where
  consumed : List ℝ
  remaining : List ℝ
  final : State m
  inputSplit : input = consumed ++ remaining
  trace : UntilGoodTrace ε (initial m) consumed final
  history : HistoryInvariant ε consumed.reverse final
  exactBins : ExactBins final
  terminal : remaining = [] ∨ Trigger ε final ∨ GoodState ε final

def checkpointEquiv (m : ℕ) (ε : ℝ) (input : List ℝ) :
    ExplicitCheckpoint m ε input ≃ Checkpoint m ε input where
  toFun r := ⟨r.consumed, r.remaining, r.final, r.inputSplit, r.trace, r.history, r.terminal⟩
  invFun r := ⟨r.consumed, r.remaining, r.final, r.inputSplit, r.trace, r.history, r.exactBins, r.terminal⟩
  left_inv r := by cases r; rfl
  right_inv r := by cases r; rfl

example {m : ℕ} {ε : ℝ} {input : List ℝ} (r : ExplicitCheckpoint m ε input) :
    (checkpointEquiv m ε input r).consumed = r.consumed ∧
      (checkpointEquiv m ε input r).remaining = r.remaining ∧
      (checkpointEquiv m ε input r).final = r.final := ⟨rfl, rfl, rfl⟩

end Starting
end CertificateChecks

#print axioms CertificateChecks.FillUp.preparedEquiv
#print axioms CertificateChecks.Starting.startingResultEquiv
#print axioms CertificateChecks.Starting.checkpointEquiv
#print axioms CertificateChecks.Starting.ready_iff

/-! Equivalence with an explicit physical-evolution record. The conversion retains its physical state function. -/
namespace CertificateChecks.Causal
open BinStretching BinStretching.OnlinePacking

structure ExplicitPhysicalEvolution (m : ℕ) (capacity : ℝ) where
  state : List ℝ → Fin m → List ℝ
  empty : state [] = fun _ => []
  step : ∀ (past : List ℝ) (x : ℝ), ListFeasible m (past ++ [x]) →
    Starting.PackingRun (fun _ => capacity) (state past) [x] (state (past ++ [x]))

def physicalEvolutionEquiv (m : ℕ) (capacity : ℝ) :
    ExplicitPhysicalEvolution m capacity ≃ PhysicalEvolution m capacity where
  toFun r := { state := r.state, step := r.step, empty := r.empty }
  invFun r := { state := r.state, empty := r.empty, step := r.step }
  left_inv r := by cases r; rfl
  right_inv r := by cases r with | mk core empty => cases core; rfl

example {m : ℕ} {capacity : ℝ} (r : ExplicitPhysicalEvolution m capacity) :
    (physicalEvolutionEquiv m capacity r).state = r.state := rfl

example {m : ℕ} {capacity : ℝ} (machine : CertifiedMachine m capacity [])
    (empty : machine.physical machine.initial = fun _ => []) (observed : List ℝ) :
    (machine.evolution empty).state observed = machine.physical (machine.run observed) := rfl

end CertificateChecks.Causal

#print axioms CertificateChecks.Causal.physicalEvolutionEquiv
