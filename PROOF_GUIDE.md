# Reading the Lean proof

**`UnitFeasible` is defined in [BinStretching/OnlineNormalization.lean:19](BinStretching/OnlineNormalization.lean#L19).**
Open that file at line 19 to begin.

To follow **individual lemma dependencies**, open the
[main theorem diagram](main-theorem-dependencies.html). It starts at
`OnlinePacking.manuscript_main`. Click a node to read its Lean statement
and file location; double-click to follow its supporting lemmas. Dashed
edges record paths through definitions or compiler-generated helpers.
The [static overview](main-theorem-overview.svg) shows the first four levels.

Every source reference below shows the actual filename and declaration
line. Paths are relative to the project directory containing this guide.
The line numbers remain useful if your Markdown viewer opens the file
without jumping to the linked line. Most source files are in the
`BinStretching/` subdirectory; declaration names are not filenames.

For a first reading, follow the first three sections. They identify the
formalized problem, the algorithm and the main proof. The remaining
sections explain the interfaces used inside that proof.

## 1. Check the formalized problem

The definitions and main theorems have explanatory comments beside the
Lean code. Read these five landmarks in order.

| Declaration | File and line | What to check |
| --- | --- | --- |
| `OnlinePacking.UnitFeasible` | [BinStretching/OnlineNormalization.lean:19](BinStretching/OnlineNormalization.lean#L19) | Nonnegative real sizes and an actual offline packing into at most `m` unit bins, not just a total-volume bound. |
| `OnlinePacking.Strategy` | [BinStretching/OnlineStrategy.lean:22](BinStretching/OnlineStrategy.lean#L22) | The rule receives only the earlier arrival list and the current size. |
| `OnlinePacking.Strategy.assignment` | [BinStretching/OnlineStrategy.lean:32](BinStretching/OnlineStrategy.lean#L32) | Each list position receives one named bin; later arrivals cannot change that assignment. |
| `OnlinePacking.manuscript_main` | [BinStretching/MainOnlineTheorem.lean:45](BinStretching/MainOnlineTheorem.lean#L45) | Fix ε, choose a threshold, then for every sufficiently large bin count choose one strategy that handles every feasible input. |
| `OnlinePacking.manuscript_main_physical` | [BinStretching/MainOnlineExecution.lean:24](BinStretching/MainOnlineExecution.lean#L24) | The same strategy gives physical insertions, conserves items with multiplicity and extends the exact earlier packing. |

Names in this guide are inside the `BinStretching` namespace.
`Fin m` names the available bins. An offline assignment need not use
all of them, so the promise is packing into at most `m` bins. Items are
identified by their list positions; repeated and zero-sized items are
neither discarded nor merged. The statements cover every finite feasible
input, and therefore every feasible finite prefix.

`UnitFeasible` asserts that an offline assignment exists.
`Strategy` receives neither that assignment nor any unseen suffix.
The strategy is a mathematical function; the theorem makes no
computational-complexity claim.

| Supporting definition or theorem | File and line | Role |
| --- | --- | --- |
| `OnlinePacking.Strategy.UnitCorrect` | [BinStretching/OnlineNormalization.lean:28](BinStretching/OnlineNormalization.lean#L28) | The load guarantee for one fixed strategy on every unit-feasible list. |
| `OnlinePacking.PrefixConsistent` | [BinStretching/OnlineStrategy.lean:38](BinStretching/OnlineStrategy.lean#L38) | Earlier item assignments agree under every extension. |
| `Feasible` | [BinStretching/Basic.lean:49](BinStretching/Basic.lean#L49) | Offline feasibility for a finite indexed collection, using capacity 12. |
| `ListFeasible` | [BinStretching/ListInput.lean:24](BinStretching/ListInput.lean#L24) | The same capacity-12 promise for a list. |
| `OnlinePacking.Strategy.normalized` | [BinStretching/OnlineNormalization.lean:35](BinStretching/OnlineNormalization.lean#L35) | Multiply only observed sizes and the current arrival by 12. |
| `OnlinePacking.EventuallyOnline.normalized` | [BinStretching/MainOnlineTheorem.lean:24](BinStretching/MainOnlineTheorem.lean#L24) | Convert the capacity bound `18 - 2 * ε` to `3 / 2 - ε / 6`. |
| `OnlinePacking.ratios_arbitrarily_close` | [BinStretching/MainOnlineTheorem.lean:85](BinStretching/MainOnlineTheorem.lean#L85) | Approach the limiting ratio from above. |

The allowed interval is
`1 / 33 ≤ ε < 2 * sqrt (19 / 3) - 5`.
The threshold may depend on ε, and the strategy may depend on ε and
`m`. The theorem does not claim the same bound for every small `m`,
or attainment of the limiting ratio.

## 2. Locate the algorithm and its conventions

| Entry point | File and line | Meaning |
| --- | --- | --- |
| `Starting.State` | [BinStretching/StartingPhysical.lean:24](BinStretching/StartingPhysical.lean#L24) | Actual contents, virtual contents and assigned accounting loads. |
| `Starting.dispatch` | [BinStretching/StartingDispatch.lean:165](BinStretching/StartingDispatch.lean#L165) | Starting-phase query priority; the query lists are defined immediately above it. |
| `Starting.advance` | [BinStretching/StartingRun.lean:22](BinStretching/StartingRun.lean#L22) | One insertion and its administrative postprocessing. |
| `Starting.bestAccept` | [BinStretching/StartingSearch.lean:54](BinStretching/StartingSearch.lean#L54) | The Best Fit definition breaks equal-load ties by the supplied order. |
| `FillUpPolicy.dispatch` | [BinStretching/FillUpDispatch.lean:145](BinStretching/FillUpDispatch.lean#L145) | Selection of the next logical fill-up action. |
| `FillUpPolicy.AlgorithmStep` | [BinStretching/FillUpAlgorithm.lean:26](BinStretching/FillUpAlgorithm.lean#L26) | Physical effect, operation trace and promotion update for a logical step. |
| `FillUpPolicy.advanceOne` | [BinStretching/FillUpOneItem.lean:93](BinStretching/FillUpOneItem.lean#L93) | Handle the current arrival, including necessary stage changes, or leave it pending at exhaustion. |

For starting-phase Best Fit, the supplied order lists previously used bins
in first-use order, followed by unused bins. The theorem concerns this
specified convention; it does not assert independence from arbitrary
tie-breaking. Fill-up selection and promotion orders are part of their
respective definitions.

A logical fill-up opening includes retirement of its predecessor, and a
stage transition includes its retirement batch. The promotion update
ends the logical operation at a settled state. Intermediate elementary
operations need not satisfy the settled-state invariants.

Virtual changes belong to the analysis and do not move physical items.
Raw state records and update functions are accompanied by invariants and
execution certificates proving that the prescribed physical packing is
legal. These entry points locate the bin-selection, bookkeeping and
update conventions to compare with the manuscript.

## 3. Follow the main proof backwards

| Order | Declaration | File and line | Role |
| --- | --- | --- | --- |
| 1 | `OnlinePacking.manuscript_main` | [BinStretching/MainOnlineTheorem.lean:45](BinStretching/MainOnlineTheorem.lean#L45) | State the unit-capacity theorem and apply normalization. |
| 2 | `Starting.manuscript_interval_online` | [BinStretching/StartingUniformOnline.lean:88](BinStretching/StartingUniformOnline.lean#L88) | Check the ε interval required by the internal proof. |
| 3 | `Starting.eventually_online` | [BinStretching/StartingUniformOnline.lean:82](BinStretching/StartingUniformOnline.lean#L82) | Choose a sufficient bin threshold. |
| 4 | `Starting.starting_canContinue` | [BinStretching/StartingUniformOnline.lean:36](BinStretching/StartingUniformOnline.lean#L36) | Advance the starting phase, or switch to a good-situation or fill-up continuation. |
| 5 | `Starting.Checkpoint.fillUp_canContinue` | [BinStretching/StartingFillUpOnline.lean:19](BinStretching/StartingFillUpOnline.lean#L19) | Extend fill-up by the current item; at exhaustion, switch to a saturated continuation. |
| 6 | `Starting.Checkpoint.anyFillUp_lowWitness_no_exhaustion` | [BinStretching/StartingUniformExhaustion.lean:23](BinStretching/StartingUniformExhaustion.lean#L23) | Rule out exhaustion while an initially low outside bin remains. |
| 7 | `Starting.Checkpoint.anyFillUp_exhausted_top_weight` | [BinStretching/StartingUniformExhaustion.lean:62](BinStretching/StartingUniformExhaustion.lean#L62) | Establish weight saturation at exhaustion when no such low bin remains. |

The bridge in steps 4 and 5 is
`OnlinePacking.canContinue_of_progress` in
[BinStretching/OnlineCausalContinuation.lean:35](BinStretching/OnlineCausalContinuation.lean#L35).
It suffices to show that each current item can be packed immediately or
that a suitable causal continuation is available. The shared exhaustion
argument applies to any certified fill-up result.

## 4. Check physical insertion and causality

| Interface | File and line | Contract |
| --- | --- | --- |
| `Starting.PackingRun` | [BinStretching/StartingPhysicalContinuation.lean:20](BinStretching/StartingPhysicalContinuation.lean#L20) | An empty execution or a sequence of one-item insertions into named bins. |
| `OnlinePacking.CausalContinuation` | [BinStretching/OnlineContinuation.lean:26](BinStretching/OnlineContinuation.lean#L26) | A fixed physical-state function admitting a legal next insertion for every feasible next arrival. |
| `OnlinePacking.PhysicalEvolution` | [BinStretching/OnlinePhysicalEvolution.lean:49](BinStretching/OnlinePhysicalEvolution.lean#L49) | A causal continuation beginning with no input and empty bins. |
| `OnlinePacking.CertifiedMachine` | [BinStretching/OnlineCertifiedMachine.lean:25](BinStretching/OnlineCertifiedMachine.lean#L25) | Internal states and invariants from which a causal continuation is constructed. |
| `OnlinePacking.CanContinue` | [BinStretching/OnlineCausalContinuation.lean:18](BinStretching/OnlineCausalContinuation.lean#L18) | A continuation starting at exactly the given physical bins after the observed prefix. |

A nonempty `PackingRun` step adds the current item to one bin, checks that
insertion's capacity and leaves every other bin unchanged. Initial capacity
is a separate premise of its general preservation lemma
(`PackingRun.capacity`, [BinStretching/StartingPhysicalContinuation.lean:39](BinStretching/StartingPhysicalContinuation.lean#L39)).
The main physical theorem starts from empty bins and explicitly states the
capacity bound.

`CertifiedMachine` chooses successors from the current state and observed
arrival. `CanContinue` requires exact agreement with the existing packing,
so changing policies cannot repack earlier items.

## 5. Separate the fill-up interfaces

| Entry point | File and line | Responsibility |
| --- | --- | --- |
| `Starting.CompletionRange` | [BinStretching/StartingCompletionRange.lean:17](BinStretching/StartingCompletionRange.lean#L17) | Numerical condition sufficient for completion. |
| `Starting.exists_completion_threshold` | [BinStretching/StartingCompletionRange.lean:22](BinStretching/StartingCompletionRange.lean#L22) | Existence of a bin threshold satisfying that condition. |
| `Starting.AnyFillUpHandoff` | [BinStretching/StartingAnyFillUpHandoff.lean:20](BinStretching/StartingAnyFillUpHandoff.lean#L20) | Physical realization of a certified fill-up result in the original bins. |
| `Starting.AnyFillUpHandoff.smallState_invariants` | [BinStretching/StartingAnyFillUpContinuation.lean:29](BinStretching/StartingAnyFillUpContinuation.lean#L29) | Frozen-bin lower bound, physical/assigned-load comparison and total assigned volume. |
| `Starting.AnyFillUpHandoff.weight_saturated_small_run` | [BinStretching/StartingAnyFillUpContinuation.lean:49](BinStretching/StartingAnyFillUpContinuation.lean#L49) | Under weight saturation, finish the remaining small items while preserving frozen bins. |
| `Starting.Result.canonical_handoff` | [BinStretching/StartingFillUpOnlineHandoff.lean:22](BinStretching/StartingFillUpOnlineHandoff.lean#L22) | The chosen physical handoff. |
| `Starting.AnyFillUpHandoff.saturated_canContinue` | [BinStretching/StartingFillUpOnlineHandoff.lean:37](BinStretching/StartingFillUpOnlineHandoff.lean#L37) | A causal continuation from a saturated handoff. |

Constructing the physical bins does not require the exhaustion argument.
Constructing a continuation under weight saturation does not require
proving that saturation has occurred. The main proof combines these facts.

## 6. Inspect the exhaustion bounds

The stage case analysis at step 6 of the main proof converts the global
bin-count condition to a residual-bin bound, then uses these lemmas.

| Case | Declaration | File and line |
| --- | --- | --- |
| Before Stage 3, ε = 1/33 | `Checkpoint.beforeThree_no_exhaustion` | [BinStretching/FillUpEarlyStageComplete.lean:26](BinStretching/FillUpEarlyStageComplete.lean#L26) |
| Before Stage 3, general ε | `Checkpoint.beforeThree_no_exhaustion_general` | [BinStretching/FillUpEarlyStageComplete.lean:55](BinStretching/FillUpEarlyStageComplete.lean#L55) |
| Stage 3A | `Checkpoint.stageThreeA_execution_size_bound` | [BinStretching/FillUpStageThreeComplete.lean:15](BinStretching/FillUpStageThreeComplete.lean#L15) |
| Stage 3B | `Checkpoint.stageThreeB_execution_size_bound` | [BinStretching/FillUpStageThreeHighComplete.lean:16](BinStretching/FillUpStageThreeHighComplete.lean#L16) |
| Stage 4 | `Checkpoint.stageFour_execution_size_bound` | [BinStretching/FillUpStageFourComplete.lean:19](BinStretching/FillUpStageFourComplete.lean#L19) |
| No initially low outside bin remains | `Result.noLow_top_saturation` | [BinStretching/StartingPairTopSaturation.lean:15](BinStretching/StartingPairTopSaturation.lean#L15) |

These declarations are in `BinStretching.Starting`.
The algebra used by these execution bounds is collected in
[BinStretching/ExhaustionAlgebra.lean](BinStretching/ExhaustionAlgebra.lean),
[BinStretching/FiniteExhaustion.lean](BinStretching/FiniteExhaustion.lean),
[BinStretching/FiniteStageTwoGeneral.lean](BinStretching/FiniteStageTwoGeneral.lean)
and
[BinStretching/FiniteHighBetaExhaustion.lean](BinStretching/FiniteHighBetaExhaustion.lean).
The main theorem uses bounds with finite error terms; normalized
inequalities also provide the connection to the manuscript's algebra.

## 7. Understand the state and execution certificates

A state records a packing and its accounting information. A certificate
proves an invariant or records a legal execution involving such states.

| Structure or relation | File and line | What it records |
| --- | --- | --- |
| `Starting.Ready` | [BinStretching/StartingReady.lean:21](BinStretching/StartingReady.lean#L21) | Physical bounds, item conservation, accounting, order and content invariants. |
| `Starting.Result` | [BinStretching/StartingComplete.lean:94](BinStretching/StartingComplete.lean#L94) | A reached starting-phase result and its execution evidence. |
| `Starting.Checkpoint` | [BinStretching/StartingCheckpoint.lean:57](BinStretching/StartingCheckpoint.lean#L57) | The reached prefix and stopping condition, with a trace that excludes passing an earlier good situation. |
| `FillUpPolicy.Prepared` | [BinStretching/FillUpPrepared.lean:21](BinStretching/FillUpPrepared.lean#L21) | A fill-up state, first-use history, parameter, order and hard-item readiness facts. |
| `RuleOne.Controller.UseHistory` | [BinStretching/FillUpUseOrder.lean:63](BinStretching/FillUpUseOrder.lean#L63) | Physical operations and bin first-use order from initialization. |
| `FillUpPolicy.Runtime` | [BinStretching/FillUpRuntime.lean:36](BinStretching/FillUpRuntime.lean#L36) | A prepared state with settled-state invariants. |
| `RuleOne.Controller.ActionTrace` | [BinStretching/FillUpTrace.lean:39](BinStretching/FillUpTrace.lean#L39) | A segment between states, including dispatcher events. |
| `FillUpPolicy.AlgorithmRun` | [BinStretching/FillUpAlgorithm.lean:64](BinStretching/FillUpAlgorithm.lean#L64) | Any partial logical execution, including a zero-step run. |
| `FillUpPolicy.Result` | [BinStretching/FillUpComplete.lean:44](BinStretching/FillUpComplete.lean#L44) | Consumed prefix, remaining input, final runtime, execution and stopping certificates. |

The starting-phase `Result` and fill-up `Result` are different
declarations in different namespaces; their filenames are given separately
above.

Some facts follow from stored evidence and are exposed as theorems:

| Derived fact | File and line | Underlying evidence |
| --- | --- | --- |
| `FillUpPolicy.Prepared.run` | [BinStretching/FillUpPrepared.lean:31](BinStretching/FillUpPrepared.lean#L31) | The stored `Prepared.history` already contains the physical run. |
| `Starting.Result.exactBins` | [BinStretching/StartingComplete.lean:104](BinStretching/StartingComplete.lean#L104) | The starting execution trace and exact initial bins. |
| `Starting.Checkpoint.exactBins` | [BinStretching/StartingCheckpoint.lean:67](BinStretching/StartingCheckpoint.lean#L67) | The checkpoint's stopping trace. |
| `Starting.Ready.physical` | [BinStretching/StartingReady.lean:32](BinStretching/StartingReady.lean#L32) | Item conservation gives total volume; `physicalBounds` supplies nonnegativity and capacity. |

Other certificates express distinct obligations. A physical operation
history alone does not assert all the parameter, search-order and hard-item
readiness facts stored in `Prepared`. Nor must an intermediate operation
history end in a settled state. The settled condition is defined by
`FillUpPolicy.Settled` in [BinStretching/FillUpRuntime.lean:31](BinStretching/FillUpRuntime.lean#L31).

An `ActionTrace` describes a segment, whereas `UseHistory` begins at
initialization and tracks first-use order. A partial `AlgorithmRun` does
not by itself imply the stopping and stage-completion conditions in a
fill-up `Result`.

Local lemmas state premises such as availability, admissible parameters
or a volume bound explicitly. The higher proof layers derive these
premises; they are not additional assumptions of `manuscript_main`.
The complete theorem statement in section 1 is the place to check the
formalized problem's assumptions.

## Verification

The build commands and the roles of the four check files are in
[README.md](README.md#build-and-verification).
The [verification record](verification.json) records the source hashes
and the results of the build, axiom audit and interface checks.
