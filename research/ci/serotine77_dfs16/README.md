# DFS16 proof repair v2

Status: PROOF_REPAIR_V2_REVIEWED_READY_UNEXECUTED. The four proof repairs and
all pin changes have been reviewed. The enabled manifest is bound into the
existing workflow. The actual continuation has not yet supplied any native
result; the first failed attempt remains explicitly failed. The held v2
manifest and preparation README remain preserved under reviews/.

## Original failed attempt

Run 51676115262 / job 159739969012 compiled the original DFS source with the
required strict flags and failed with four proof-normalization residuals.
Replay and imported audit did not start. The failed attempt is preserved at
checkpoint d20e7bdf845adfc18b5d8ad1e6064ad66352a44d, including:

research/checkpoints/serotine77-dfs16/failed/51676115262/raw_job_159739969012.log

No failed target object is reused. The v2 gate performs the same complete three
target stages from a clean target-object path.

## Exact source change and unchanged theorem contracts

The repaired source is source/DFS.lean.txt: 15,511 bytes, SHA256
257dc991750bd04db067085e4c3039b94b02c8a8a3339d34e2255a884f1b9b21,
Git blob 0b948f232723a8e1064ed8bb9746a43d7fb0a93f. Its immutable path is:

research/checkpoints/serotine77-dfs16/repair-v2/DFS.lean.txt

at checkpoint d20e7bdf845adfc18b5d8ad1e6064ad66352a44d.

Root changed only four proof-body sites: one existing simp-only list gained
ite_true, and three UInt64 zero-equality branches gained rfl.
source/REPAIR.json and source/proof-repair.diff are exact copies of the
published repair records. No theorem premise, conclusion, or definition was
changed.

The sixteen-endpoint imported audit remains byte-identical:
f3ee218ad7dfa0005797b83526a78c9e05ef2c984e1cf29f46a7a859db16051a.
The original contract ledger remains byte-identical:
4178fc0ba0d6d10bb46ab4467c9eaab7e095f577e86e0bc86890295b7823e0a6.

The ledger's producer remains the ORIGINAL source
282ec74ed9a1e1bd4efe424c9cfe66f3de107a788f4cf6265b87f5f1591c4e5e.
That original is preserved as source/DFS.original.lean.txt for metadata
inspection only. The controller binds its exact bytes, binds the new repair
record, and mechanically compares all sixteen complete declaration headers
against the repaired source. The historical ledger is not rewritten or
relabeled as though it originally described v2.

## Unchanged execution controls

The exact six accepted dependencies remain Norm, ClearBit, PairSum, Scans,
Step, and Horizon. Their source/object pairs, original acceptance metadata,
seven-node project closure, and thirty-three existing archive-part Git blobs
are unchanged. No accepted dependency is compiled or replayed. Norm retains
its original warning_as_error=false qualification. Historical SOURCE_BINDING
metadata is retained as context; accepted Step source remains 5925e3fa...,
as pinned in input_plan.json.

The bounded helper, official Lean 4.19.0 archive/compiler pins, official
checker source/binary pins, one CPU/thread, 4 GiB address space, 1,200-second
CPU/wall limits, and 64 MiB stack are unchanged. So are all five strict flags:

-j1 -s65536 -DautoImplicit=false -DElab.async=false -DwarningAsError=true

The stage order remains strict compilation, official replay of the SAME
emitted object, and all sixteen explicit full-type/#print-axioms examples.
Only propext, Classical.choice, and Quot.sound are permitted. Hash checks,
exact object inventory, first-failure stopping, raw logs, actual commands,
partial-object retention, and native token isolation remain unchanged.

The control, check_inputs, prepare, bind_runtime, axioms, verify, and main
function bodies are byte-identical to the original controller. Only constants,
source binding checks, and the additional historical-ledger/header validation
changed. controller-repair.diff and metadata-repair.diff record the changes.

## Local verification and preservation

static_validation.json records data-only metadata validation, all sixteen
header comparisons, unchanged accepted records/transports, and unchanged
native-stage function bodies. It is not a native acceptance receipt.
The old controls and their old reviews remain under prior_controls.

publication_files.json describes the local files and existing payload blobs.
Root separately edits workflow.yml to bind the repaired source/checkpoint
and final reviewed manifest. There has been no remote mutation or native
execution during this v2 control preparation, and no P196 resolution claim.
