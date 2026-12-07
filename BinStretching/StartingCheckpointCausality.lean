module

public import BinStretching.StartingCheckpointUnique

/-! # A starting-phase stopping point is unchanged by any future suffix

The stopped checkpoint is reconstructed with the same trace and physical
state. Uniqueness then identifies the checkpoint returned on the extension.
-/

@[expose] public section

namespace BinStretching.Starting

def Checkpoint.extendStopped {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (suffix : List ℝ)
    (stopped : Trigger ε checkpoint.final ∨ GoodState ε checkpoint.final) : Checkpoint m ε (input ++ suffix) where
  consumed := checkpoint.consumed
  remaining := checkpoint.remaining ++ suffix
  final := checkpoint.final
  inputSplit := (congrArg (fun xs => xs ++ suffix) checkpoint.inputSplit).trans (List.append_assoc _ _ _)
  trace := checkpoint.trace
  history := checkpoint.history
  terminal := Or.inr stopped

theorem Checkpoint.stopped_extension_same {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (suffix : List ℝ)
    (stopped : Trigger ε checkpoint.final ∨ GoodState ε checkpoint.final)
    (extended : Checkpoint m ε (input ++ suffix)) :
    extended.consumed = checkpoint.consumed ∧
      extended.remaining = checkpoint.remaining ++ suffix ∧ extended.final = checkpoint.final :=
  extended.same_execution (checkpoint.extendStopped suffix stopped)

theorem Checkpoint.unfinished_extension_same {m : ℕ} {ε : ℝ} {input : List ℝ}
    (checkpoint : Checkpoint m ε input) (suffix : List ℝ) (unfinished : checkpoint.remaining ≠ [])
    (extended : Checkpoint m ε (input ++ suffix)) :
    extended.consumed = checkpoint.consumed ∧
      extended.remaining = checkpoint.remaining ++ suffix ∧ extended.final = checkpoint.final :=
  checkpoint.stopped_extension_same suffix (checkpoint.terminal.resolve_left unfinished) extended


end BinStretching.Starting
