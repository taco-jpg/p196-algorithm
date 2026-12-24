# P196 transparent fourth-coordinate SCC checkpoint

**P196 remains unresolved. Canonical repository integration remains pending.**
No physical cycle witness or conclusion about the particular orbit of196 is supplied.

This archive preserves the recovered original proofs, source/object bytes, saved graph,
new SCC certificate, independent reviews, identity manifests, execution runner, and every
recorded successful, failed, or explicit no-launch attempt. Archive creation executes no
compiler, official checker, numerical search, network request, or upload.

## Exact mathematical scope

The intended new physical theorem retains the original `TransparentCycle.Cycle m Q`,
positive m, width at least four, head zero, coefficient bounds18, and the actual full
temporal closing edge. The proposed exclusions concern fourth-coordinate triples
(4,9,0), (4,9,12), (4,9,15), (10,8,2), (10,8,6), (10,8,7), (10,8,11).
These restrictions neither assert arbitrary First228 applicability nor realize a physical cycle.

The preserved graph computation reports 2299 vertices, 4520 edges,
1304 strongly connected components, and cyclic component sizes [987, 9, 2].
It refines the previous 1005 retained triples to 998 directed-cycle-supported triples.
These are saved computational observations. The actual Lean acceptance status of each
current source is listed below; a numerical result is never promoted by packaging.

## Receipt-derived current-source status

Locally passed current modules: **2/21**.
Their imported endpoint audits: **1**.
A local pass requires strict build0, official same-object replay0, imported audit0,
permitted axiom inventories, and matching current source/object hashes. It does not
mean the repository's canonical integration gate has run.

| Current module | Receipt-derived status | Audited endpoints |
| --- | --- | ---: |
| `TransparentFourthSccCount` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccCountAlgebra` | OBJECT_PRESENT_VERIFICATION_INCOMPLETE | 0 |
| `TransparentFourthSccCountPair108` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccCountPair49` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccCountRow10` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccCountRow4` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccCycle` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccData` | LOCAL_STRICT_BUILD_REPLAY_AUDIT_PASS | 0 |
| `TransparentFourthSccFast` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccRank10` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccRank11` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccRank12` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccRank13` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccRank14` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccRank15` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccRank16` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccRank3` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccRank4` | LOCAL_STRICT_BUILD_REPLAY_AUDIT_PASS | 1 |
| `TransparentFourthSccRank5` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccRank6` | SOURCE_ONLY_UNLAUNCHED | 0 |
| `TransparentFourthSccRank7` | SOURCE_ONLY_UNLAUNCHED | 0 |

## Preserved attempt history

| Attempt | Classification | Recorded stage outcomes |
| --- | --- | --- |
| `scc_gate/TransparentFourthSccCount/01/receipt.json` | recorded_failure | build:-9 |
| `scc_gate/TransparentFourthSccCount/02/receipt.json` | recorded_failure | build:0; replay:-9 |
| `scc_gate/TransparentFourthSccCountAlgebra/01/receipt.json` | operator_interruption_compiler_verdict_unobserved | build:0; replay: operator Ctrl-C; execution-session exit 130; compiler exit unobserved |
| `scc_gate/TransparentFourthSccData/01/receipt.json` | closed_no_compiler_launch | no compiler launch |
| `scc_gate/TransparentFourthSccData/02/receipt.json` | recorded_failure | build:1 |
| `scc_gate/TransparentFourthSccData/03/receipt.json` | recorded_local_pass | build:0; replay:0; audit:0 |
| `scc_gate/TransparentFourthSccFast/01/receipt.json` | operator_interruption_compiler_verdict_unobserved | build: operator Ctrl-C; execution-session exit 130; compiler exit unobserved |
| `scc_gate/TransparentFourthSccRank4/01/receipt.json` | recorded_local_pass | build:0; replay:0; audit:0 |

## Recovery and verification

`MANIFEST.json` binds every payload file by SHA256 and byte count. It excludes itself
and `MANIFEST.sha256` to avoid a circular digest; `MANIFEST.sha256` binds its exact bytes.
All archive entries are ordinary files with fixed timestamps and deterministic ordering.
Symlinks are resolved explicitly to verified file bytes; no executable toolchain is bundled.
The six original package directories retain their original layouts and manifests.
Private ZIP members retain exact runnable `.lean` source paths. The `.lean.txt` convention
applies only to unregistered source snapshots staged in Git `research/checkpoints`; it
does not rename source members in this standalone Library archive.
The complete working import tree is under `scc_analysis/lean_env` with the older overlay
under `lean_env`. Failed source variants and historical draft labels remain unchanged.

Use an independently verified Lean4.19.0 runtime and official lean4checker commit
`e11f65c651edd58d68ba260015d2bfde5102cd7f`. Runtime hashes and the original installation
receipts are recorded in `runtime/runtime_recovery.json`; binaries are deliberately absent.
After relocation set LEAN_SYSROOT to that runtime and LEAN_PATH to the archive's
`scc_analysis/lean_env` followed by `lean_env`. The preserved runner contains historical
absolute paths: inspect it before any separately authorized new execution.
Do not rerun completed queries or accepted proof replays merely to restore this checkpoint.
Canonical replay reuse still requires the exact accepted ledger keys and traces described
in `runtime/README.md`; standalone logs are not replacement canonical ledger entries.
The original runner, revised v2 runner, and exact change receipt are retained. V2 keeps
one CPU/thread and the same per-process limits while selecting the recorded permitted
CPU and recording per-phase user/system CPU deltas. An available queue runner is also
preserved. These runner changes do not convert interrupted attempts into completed checks.

## Failure interpretation

The Count -9 outcomes establish SIGKILL termination. The recorded cumulative child-RSS
upper bounds are not isolated replay memory traces. No available cgroup OOM counter delta
or per-process OOM record establishes a cause. The exact read-only observation is preserved
in `runtime/count_rc9_memory_observation.json`; missing controller files do not rule out OOM.
Fast01's explicit operator Ctrl-C is a separate event: execution-session exit130 was
observed, while the compiler exit code was not captured. Its interrupted intent and
before-interruption snapshots remain preserved. This is not a compiler rejection or
accepted theorem, and no missing compiler outcome is inferred from the session exit.

`CHECKPOINT_STATUS.json` is the generated current summary. Source-review reports and older
draft status files remain historical evidence and do not override actual gate receipts.
All mathematical and canonical-integration limitations remain explicit.
