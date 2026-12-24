# Same-PR retry after the first failed build

Status: SOURCE REPAIR PENDING THE OFFICIAL GATE. P196 remains unresolved.
The first run and build FAILED; no target theorem is accepted by that run.
This file is the current operational record. REVIEW.md and the earlier local
static-check records preserve the initial packet's pre-run state.

PR491 retains the same source branch and the same r9 base branch. The previous
source head is41f8b3d98cd04f463a7f071eadd674582978d471. The canonical --changed
base remains ba9a47fb894c45e41265878235980cf599aeb4d9. Scope remains exactly six
new modules, twelve registered endpoints and125 source imports (119 accepted
dependencies). No additional mathematical module or registry endpoint is added.

## Actual first-run outcome

Run51646214327/job159640686714 restored the exact r9 cache and passed the actual
125-source input hash check. Canonical rules passed. The build failed in
SaturatedTargetConverse.lean at38:6,108:6 and89:56. Kernel replay and the endpoint
axiom audit did not run. Domain, Actual and SaturatedTarget produced build-only
objects; Converse, GuardControl and Characterization produced no objects.

ci-run-51646214327/ preserves the complete original report, wrapper receipt,
input-check record, job log, verifier log, full recorded build diagnostic tail,
watchdog record, intake receipt, initial inputs and six exact source snapshots
ending .lean.txt. Its artifact identity binds artifact17793125789,729633 bytes,
SHA256 bb544db6f20688ddd36e1d413d96720c6fa6e0e1e3055c1869acdd65e7bca70f.
PRESERVED_FILES.json records all preserved textual evidence hashes.

## Narrow source repair

Only SaturatedTargetConverse proof terms change. The two bounded-[9,9] branches
explicitly derive equality to9 before arithmetic; the final list equality uses
definitional reduction after the existing simplification. Imports and both
theorem statements are unchanged. Repaired source SHA256:

04ed29ffd1cf48331830594cec248e4af21be0a97c014482c77f9240ed73e631

retry-converse-repair/ retains the exact proposed source, diff and source-only
repair record. No local native Lean invocation or acceptance is claimed.

## Authentic continuation cache and unchanged gate

The sole workflow change is the exact restore key. The first failed run saved:

lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-bc158dd87dc895e6ae37a2b42aeceedb7ff5389d-51646214327-1

The merge SHA in this key is distinct from the source head. This same-PR retry
restores only that authentic key, without fallback, and keeps fail-on-cache-miss
true. A retry hit has not yet been observed. The normal unique save key remains
unchanged. No Lake trace or kernel replay ledger is created or edited manually.

All six original policy files, the canonical verifier, check_inputs.py and the
r9 run_verification.py bytes remain unchanged. Limits remain one CPU,8GiB,
1200 seconds per native process and3600 seconds for the complete gate. The
actual import closure and each accepted dependency source are checked against
the frozen r9 base. All twelve endpoints still require the genuine build,
same-object kernel replay and allowed-axiom audit before acceptance. Catalog,
reference, checkpoint and preservation maintenance commands are unchanged.

The retry is published on the existing CI-only PR, without merging into r9 or
main. Local preparation performs only source/hash/syntax/input checks. Its
delta payload is based on the exact previous source head, not on a guessed
current branch state.
