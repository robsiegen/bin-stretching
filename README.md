# Bin stretching: Lean formalization

This project formalizes the main online bin-stretching theorem of
*Improved online load balancing with known makespan* in Lean 4.

**Start with `UnitFeasible` in [BinStretching/OnlineNormalization.lean:19](BinStretching/OnlineNormalization.lean#L19).**
It defines the offline packing promise. The [proof guide](PROOF_GUIDE.md)
gives the reading order, with a filename and declaration line for every
recommended entry point. Paths are relative to this project directory.

The [main theorem dependency diagram](main-theorem-dependencies.html) shows
individual supporting lemmas extracted from the compiled proof terms.
Click a result to read its statement; double-click it to follow its
dependencies. A [static overview](main-theorem-overview.svg) shows the first
four levels. Both can be opened without running Lean or installing packages.

“Reachable” counts the lemmas used by the selected theorem. Other library
lemmas support additional results, definitions, proof scripts and checks.

## Main result

For every fixed
`1 / 33 ≤ ε < 2 * sqrt (19 / 3) - 5`, sufficiently many bins admit one
online strategy with stretching factor `3 / 2 - ε / 6`.
The strategy is chosen before the input and handles every finite list of
strictly positive real item sizes that fits offline into that many unit bins.
It sees only earlier item sizes and the current arrival.

| Definition or theorem | File and line | Meaning |
| --- | --- | --- |
| `OnlinePacking.UnitFeasible` | [BinStretching/OnlineNormalization.lean:19](BinStretching/OnlineNormalization.lean#L19) | An actual offline assignment into at most `m` bins of capacity 1. |
| `OnlinePacking.Strategy` | [BinStretching/OnlineStrategy.lean:22](BinStretching/OnlineStrategy.lean#L22) | The information available to the online rule. |
| `OnlinePacking.Strategy.assignment` | [BinStretching/OnlineStrategy.lean:32](BinStretching/OnlineStrategy.lean#L32) | One named bin for each item position, unchanged by later arrivals. |
| `OnlinePacking.manuscript_main` | [BinStretching/MainOnlineTheorem.lean:45](BinStretching/MainOnlineTheorem.lean#L45) | The main theorem, with its quantifiers and hypotheses annotated. |
| `OnlinePacking.manuscript_main_physical` | [BinStretching/MainOnlineExecution.lean:24](BinStretching/MainOnlineExecution.lean#L24) | Legal physical insertions, item conservation and continuation from the exact earlier bins. |

These names are inside the `BinStretching` namespace. Equal-sized items
retain their distinct list positions. Internal proofs use offline
capacity 12 and online capacity `18 - 2 * ε`; normalization divides the
capacity bound by 12.

The bin threshold may depend on ε. The upper endpoint for ε is excluded;
the limiting ratio is approached from above. The strategy is a mathematical
function constructed using classical choice, with no running-time claim.

## Numerical corollaries

| Guarantee | Sufficient bin count | Declaration and location |
| --- | --- | --- |
| Stretching factor `148 / 99` | `m ≥ 64,000,064` | `ratio_148_over_99`, [BinStretching/MainOnlineTheorem.lean:59](BinStretching/MainOnlineTheorem.lean#L59) |
| Ratios arbitrarily close above `(28 - 4 * sqrt (19 / 3)) / 12` | A threshold for each positive tolerance | `ratios_arbitrarily_close`, [BinStretching/MainOnlineTheorem.lean:85](BinStretching/MainOnlineTheorem.lean#L85) |

The explicit bin counts are sufficient bounds, not claims of optimality.

## Proof organization

The main argument advances the starting phase on each arrival. When it
reaches a good situation, a continuation packs all feasible future items.
Otherwise it transfers the current physical bins to the fill-up phase.
The fill-up counting argument establishes either progress or weight
saturation, from which a small-item continuation finishes the packing.

| Part | Entry point |
| --- | --- |
| Starting phase and choice of continuation | `starting_canContinue`, [BinStretching/StartingUniformOnline.lean:36](BinStretching/StartingUniformOnline.lean#L36) |
| One-item fill-up continuation | `Checkpoint.fillUp_canContinue`, [BinStretching/StartingFillUpOnline.lean:19](BinStretching/StartingFillUpOnline.lean#L19) |
| Shared exhaustion argument | `Checkpoint.anyFillUp_lowWitness_no_exhaustion`, [BinStretching/StartingUniformExhaustion.lean:23](BinStretching/StartingUniformExhaustion.lean#L23) |
| Existence of a sufficient bin threshold | `exists_completion_threshold`, [BinStretching/StartingCompletionRange.lean:22](BinStretching/StartingCompletionRange.lean#L22) |
| Conversion to unit offline capacity | `EventuallyOnline.normalized`, [BinStretching/MainOnlineTheorem.lean:24](BinStretching/MainOnlineTheorem.lean#L24) |

The [proof guide](PROOF_GUIDE.md) locates the algorithm definitions,
physical and causal interfaces, stage bounds, and state certificates.
It also explains which local hypotheses are derived by the main proof.
Physical contents, virtual contents and assigned accounting loads are
distinct: bookkeeping changes do not move previously packed items.

The formalization specifies selection orders. For starting-phase Best Fit,
equal-load ties choose the first eligible maximum in the supplied bin order;
see `bestAccept` in
[BinStretching/StartingSearch.lean:54](BinStretching/StartingSearch.lean#L54).
The fill-up invariants apply after a logical operation and its promotion
update, as specified by `AlgorithmStep` in
[BinStretching/FillUpAlgorithm.lean:26](BinStretching/FillUpAlgorithm.lean#L26).

## Build and verification

The project pins Lean and Mathlib to **4.36.0** in
[lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and
[lake-manifest.json](lake-manifest.json). Install
[Lean via elan](https://lean-lang.org/install/) and Git, then run these
commands from a fresh checkout:

```sh
lake exe cache get
lake --no-cache build
lake --no-cache env lean Audit.lean
lake --no-cache env lean CausalCheck.lean
lake --no-cache env lean SimplificationCheck.lean
lake --no-cache env lean CertificateCheck.lean
```

The first command downloads the pinned dependencies and Mathlib's compiled
cache. Later commands check the project without automatic cache downloads.
Keep the committed manifest when reproducing this version.

With Python 3 installed, `python scripts/check.py` runs the build and all
four checks and rejects any reported axiom outside `Classical.choice`,
`Quot.sound` and `propext`. On Windows, `./Check.ps1` runs the same check.
The [GitHub Actions workflow](.github/workflows/lean.yml) performs these
checks automatically for pushes and pull requests.

An existing shared dependency installation can be used instead of fetching
another copy. On Windows, run
`./Use-SharedMathlib.ps1 -SharedPath <shared-package-directory>` before any
Lake command. This validates every pinned package against that installation's
`dependency-lock.json` and writes local `.lake/package-overrides.json`.
Existing overrides can be validated with `./Use-SharedMathlib.ps1`.
These machine-specific paths and compiled files are ignored by Git.

The library contains **453 proof modules** and **2,132 theorems**.
[Audit.lean](Audit.lean) inspects 2,516 declarations, including 384
supporting definitions. [CausalCheck.lean](CausalCheck.lean) checks the main
integration interfaces. [SimplificationCheck.lean](SimplificationCheck.lean)
checks construction equivalence and the independent Stage-3A calculation.
[CertificateCheck.lean](CertificateCheck.lean) verifies equivalence with
explicit certificate records. [verification.json](verification.json)
records the checked source hashes and results.

## Reading the diagrams

GitHub displays the [static overview](main-theorem-overview.svg). To use
the interactive diagrams, download or clone the repository and open
[main-theorem-dependencies.html](main-theorem-dependencies.html) or
[proof-files.html](proof-files.html) in a modern browser. Both work offline;
their source links are relative to the repository directory. The theorem
diagram embeds declarations and proofs. The file diagram shows imports.

## License

This formalization is licensed under the [Apache License 2.0](LICENSE).
Its dependencies are distributed under their respective licenses.
