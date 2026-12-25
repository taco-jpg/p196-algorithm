# Bounded original TwoInverses diagnostic

Preparation only; no native execution, replay, ref mutation, or workflow activation.

Driver: c50268c3a3772cc897f6b9f1d70f1b591e1e82a2 (20688 bytes).
Workflow: cea28ca4f15392f9743be00418a427f83dee4099 (4097 bytes).
Both blobs were fetched after creation with exact byte equality.
Workflow path: .github/workflows/research-serotine90-isolated-two-inverses.yml.
Driver path: research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-control-ancestors/diagnose_two_inverses.py.
BASE_COMMIT_PENDING rejects before runtime installation/download. Root binds it only after the intended completed checkpoint.

## Original source

P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsTwoInverses.
Source blob04845735edddd48f77c8e2bd3eda99c70fd376c1, 15924 UTF-8 bytes.
Sole import: P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsOneInverse.
Sole public audit: fixed_controls_have_two_nongrowth_ancestors.

The temporary diagnostic source changes exactly one line:
`set_option maxHeartbeats 16000000` to `set_option maxHeartbeats 200000`.
The replacement is invertible; resulting source has15922 bytes. All statements, proof bodies, imports, other options, public audit declarations remain exact.
Command: lake env lean -Dtrace.profiler=true -Dtrace.profiler.threshold=100 -o $RUNNER_TEMP/serotine90-isolated-two-inverses-evidence/TwoInversesDiagnostic.olean P196/Actual196NongrowthAdjacency/ZeroGapNonemptyControlsTwoInversesDiagnostic.lean.
One compiler invocation only; 300-second wall/CPU caps,8GiB address-space limit, one Lean thread.
No lake build, old-proof compile, official kernel replay, or imported endpoint audit.

## Actual failed packet

Sourcee7ed0790f45139fff9a6f4822577df4a6ba49b91, run51692500676, job159794091346.
Original artifact17811758239: serotine90-nongrowth-control-ancestors-evidence-51692500676-1.
ZIP12848364 bytes; SHA256420db5dfbaf59e2c1663446397b8e46b0e4fcf1c02d46139c96d3099576ae8eb.
Bindings22044 bytes; SHA256c7fb10a9df0243f7f379626ea1735f476ff509572611cc4777e2590276b95810.
Report805753 bytes; SHA2561b123b856c35a0ca1fc605ee3bcaa346f26312481c3b0ae45d3596e5c0406560.
Ledger2747 bytes; SHA2569fe824c5203c9579feee7dc04b94eca459e257bb9bd4b86e13005b04cb971c4f.

The actual timeout was exit124 at300 seconds. All seven TwoInverses products were missing; all seven ThreeInverses products were present. Neither target received an official replay/audit. The diagnostic reads the original report status literally, requiring non-passed status without inferring its exact label.
Available failed target products, raw report/intake/bindings/ledger, original sources are preserved under original/failed. ThreeInverses products remain unaccepted provenance; none enters the import cache. Its original trace is printed.

## Accepted import reuse

Exact original accepted Neighbour artifact17811200485/run51690396111 supplies Foundation plus OneInverse.
Unchanged helper blobb672d6056c8d3305aff4567de84eea52c936f58e validates the complete original producer3-module/5-audit receipt, source/object/trace identities, original Foundation92af authority.
The driver invokes those existing pure validation functions directly; it does not call the helper's native-gate main or require failed active roots/registry to be reintroduced.
Only14 accepted products plus unchanged original accepted ledger are installed.
The original failed packet's accepted imports must match those same exact15 files.

Before/after snapshots cover all15 bytes, inode,mtime_ns,ctime_ns plus protected source/control bytes. Both canonical targets'14 output paths stay absent. The sole output object resides in the diagnostic evidence directory. No ledger keys are synthesized.
Full stdout/stderr stream into retained files before process completion. Outcome metadata always states official_acceptance=false.

No source location is diagnosed merely from the timeout. The bounded original-source profiler supplies the next factual observation. Independent zero_gap_review source/interface review: PASS. It confirmed the exact one-line source delta, original acceptance validators,15-file installation/preservation, ThreeInverses provenance-only scope, one bounded profiler command, canonical-output absence, guarded base, and no official-acceptance claim. Review native/ref actions: zero.
