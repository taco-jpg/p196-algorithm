# Exact saved native22 CNF refutation

Status: source ready, Lean verification pending.

This packet checks the already saved native22 refutation using Lean 4.19.0's existing `Std.Tactic.BVDecide.LRAT.check` and its soundness theorem. The unchanged proof source is [Checked.lean](../../../lean/P196/FoldedDFAMonitor/Native22Refutation/Checked.lean).

The compact input has 19,462 clauses and 12,063 variables. Its saved trace has 22,118 actions, including 11,649 RUP additions and 384,951 hints. The extraction recorded no RAT additions, tautologies, duplicate clause literals, or proof-only variables. The proof source first checks the exact compact-to-original-variable relabeling, checks the saved trace by kernel reduction, and then derives unsatisfiability of the selected original-variable core.

## Accepted dependency baseline

The frozen baseline commit is `053a8a0eac4860fdf2d8c09dbd13d0e45fbcdd0a`. It contains 25 previously accepted source modules: the 23 bounded trace-data modules and the two separately accepted shared-data modules. Checked imports 24 of these modules. The additional shared SelectedData module retains its existing registration and primary receipt but is outside Checked's import closure.

The unchanged repository verifier supports `--changed <commit>`. This gate uses that frozen, source-bound accepted baseline and selects exactly one new module with four audited endpoints. Imported source and object identities are bound to the original successful receipts before Lean runs. No replay-ledger entry is created by the restoration helper, and no second official replay of CoreData or TraceData is requested.

The source/data acceptance reports, all source pins, and the precise inherited scope are recorded in [source_manifest.json](source_manifest.json) and [the baseline inventory](../../../reproduction/actual196_native22_kernel_41ada/accepted_dependency_baseline.json). The gate uses an 8 GiB address-space limit and the previously reviewed 1,200-second per-Lean-process supervisor.

## Exact input provenance

The original native query SHA-256 is `37663ca7961bf8a9ac5fd29608278004fa0cd2da7c6eb868a5b47961246b8372`. The saved extraction commit is `ee10fb7f271492b4dd714b695bf6c35349e1a3e5`. All four input byte counts, Git blobs, and SHA-256 values are fixed in the source manifest. The [reproducer](../../../reproduction/actual196_native22_kernel_41ada/reproduce_checked.js) reads those exact saved files and reproduces the unchanged Checked source. It performs no search, trajectory evaluation, or external proof-checker run.

## Verification and publication scope

The four endpoints are `core_relabel_exact`, `compactCore_checked`, `compactCore_unsat`, and `selectedCore_unsat` in namespace `Agent104.DFASafety.Native22Refutation`. Full acceptance requires compilation, a complete official kernel replay, and the unchanged repository axiom audit. Successful objects, traces, source, and their official accepted keys are exported with the primary receipt.

This workflow preserves evidence on its owned proof branch. Aggregate main publication is coordinated separately under the existing publication guards. The original-DFA-to-selected-CNF implication is a separate formalization. This packet does not itself establish a DFA state bound, construct an invariant, or resolve P196.
