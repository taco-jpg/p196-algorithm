# Assigned DFS16 gate

Status: REVIEWED_READY_UNEXECUTED. Exact source, type, provenance and controls
were reviewed. The enabled manifest is bound into the replacement existing
workflow; actual native results remain pending. The original held manifest
and independent reviews are preserved under reviews/. The original branch
returned404 during preparation; only that same finite route is restored.

## Exact scope

One target: P196.K1WindowRetention.DFS, sixteen selected endpoints. The original
source is 15,467 bytes, SHA256
282ec74ed9a1e1bd4efe424c9cfe66f3de107a788f4cf6265b87f5f1591c4e5e.
The corrected explicit imported audit is 6,951 bytes, SHA256
f3ee218ad7dfa0005797b83526a78c9e05ef2c984e1cf29f46a7a859db16051a.
The unchanged full-type contract ledger is bound by
4178fc0ba0d6d10bb46ab4467c9eaab7e095f577e86e0bc86890295b7823e0a6.
The source and audit are preserved at checkpoint
5a72d33cdf3b15a2e4c0874cb60547f656d60996.

All source hypotheses, finite horizons, retained-prefix witnesses, and strict
UInt64 no-wrap conditions remain unchanged. These theorems concern the verified
functional DFS abstraction. This packet makes no P196 resolution claim or
claim about a concrete C++ memory layout or execution trace.

## Accepted dependency closure

| Module | Project imports |
|---|---|
| P196.K1MaskNormalization.Norm | none |
| P196.K1MaskNormalization.ClearBit | none |
| P196.K1MaskNormalization.PairSum | ClearBit |
| P196.K1WindowRetention.Scans | Norm |
| P196.K1WindowRetention.Step | Scans, PairSum |
| P196.K1WindowRetention.Horizon | Step |
| P196.K1WindowRetention.DFS | Horizon |

The two leaf modules also import official Init modules. DFS additionally imports
Init.Data.UInt.Lemmas. The transitive project closure has exactly seven nodes:
six accepted inputs and this single new target. No accepted dependency is
compiled or replayed. No prior original22 or held3 target is selected.

The input plan fixes all twelve accepted source/object hashes and byte counts.
The original Nat12 accepted archive contains all six pairs directly. Its
4,773,561 original bytes have SHA256
046808fe775c8f004fc1d18920816cec30b0086c1676d2aa7fb1158b5c1ac54f.
Transport uses thirty-three already existing Git blobs from checkpoint
0479fca08ce2c03869c84882222ae762c0f93023. There is no new object encoding or
repackaging. Each encoded part is verified against its Git blob identity,
SHA256, and size before decoding the original archive. Only the six pairs and
seven bound original provenance files are read for restoration; nested archives
are not extracted. The intact original ZIP is retained in actual evidence.

### Historical qualifications

Norm's successful original compilation did not enable warning-as-error.
Its original warning_as_error=false receipt and original replay/audit bindings
are preserved. This historical compilation is not relabeled strict.

source/SOURCE_BINDING.json is unchanged historical producer metadata, not the
authority for current accepted imports. Its earlier Step source reference
ac81970a differs from the accepted Step source
5925e3fa838658b5a252370743ec3649666b9c1945b897e409cd385b2517ddc7.
The controller uses only the latter exact accepted source/object pair from
input_plan.json and the accepted Nat12 archive. The complete original Word40
dependency-binding metadata is retained as historical context; only the six
listed modules enter the payload.

## Execution after root review

The only target stages are serial and stop on the first failure:

1. Strict DFS source compilation with -j1 -s65536 -DautoImplicit=false
   -DElab.async=false -DwarningAsError=true and one -o destination.
2. The official lean4checker replays the exact emitted DFS object, whose hash
   is recorded before and after replay.
3. Lean imports that object for all sixteen unchanged explicit full-type
   examples and all sixteen #print axioms commands, with the same strict flags.

The source compilation and imported audit must report exactly the selected
sixteen endpoints, with only propext, Classical.choice, and Quot.sound allowed.
Their per-endpoint axiom sets must agree. The imported audit has no -o argument.
Accepted source/object hashes are checked before and after each target stage,
and the object inventory is exactly six before compilation and seven afterward.

The official Lean 4.19.0 archive, compiler binary, checker source commit, and
checker binary are pinned. The checker is built once using the unchanged
previously successful bootstrap procedure. bounded.py is unchanged from the
accepted 4 GiB policy: one CPU, one thread, 4 GiB address space, 1,200 seconds
CPU and wall time, and 64 MiB stack per native stage. Thus the packet permits
one official-checker bootstrap and three target stages, with zero old proof
executions. Native child environments contain no GitHub or Actions token.

Running/final receipts preserve actual commands, exit codes, resource limits,
raw log hashes, runtime identities, exact source/object identity, and original
dependency provenance. Any partial emitted object remains in failure evidence.
The root-owned workflow uploads evidence on success or failure and performs no
Git write. The complete executed workflow is included in that evidence.

## Local preparation checks

Only Python metadata/source inspection, exact archive-member hashing, and
syntax parsing were used while preparing this packet. validate_metadata()
performs data-only checks and does not enable or execute the gate. The CLI
requires the reviewed activation flags, exact single branch, push event, and
first run attempt before importing the bounded native-stage helper.

The publication map distinguishes small local control files from thirty-three
existing payload Git blob references. workflow.yml is a proposed replacement
for .github/workflows/research-serotine77-tailbridge.yml only. The root owns its
final manifest pin and activation. This directory and its exact text files are
also persisted in the agent session store.
