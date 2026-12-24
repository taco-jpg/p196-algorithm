# Final hosted control delta review

**PASS — STATIC_DELTA_REVIEW; ACTIVATION_UNEXECUTED_BY_REVIEWER; NATIVE_CALLS_0.**

Scope: the final signal-handling delta relative to runner278815cd, 和 the corrected root-owned activation script. The prior harness/math/import review was retained, without repetition. This note supersedes earlier control-byte identities; mathematical source status remains `SOURCE_ONLY` pending actual execution.

## Exact inspected identities

| File | Bytes | SHA256 |
| --- | ---: | --- |
| `/tmp/p196-r58-la2tsyro/activate_packet.py` | 4319 | `e4c4fb6baf3ab4a0170604bade8a2786eb8bdcb238b9cbda8e928c1fd323404d` |
| `hosted/runner.py` | 43482 | `e86124ecb6e99db9fb7a4a7b336f1652eeb622ec9a73cddd22f81de1e357e568` |
| `hosted/pins.json` | 98615 | `4cbd19a39142576e370a2d9b57d73686f86d06bea7361ba338a2deb5127eff5d` |
| `hosted/PUBLICATION_FILES.json` | 22510 | `96b453195d04dde049e465d0f0cd6818d39c473b02a5d6f925eddd4b7fc4e225` |
| `hosted/workflow.yml.txt` | 1531 | `51604aa2ebb810abc1ed4a0e79fdd4e4fe4e2e7537875897f61cc85fd0c21c7e` |

Relative packet paths above use `/tmp/p196-r58-la2tsyro` as their parent.

## Signal delta: PASS

`NativeInterrupted` turns SIGTERM/SIGINT into exceptions handled by the previously reviewed failure/cleanup path. Both signals are blocked across Popen construction, assignment, PID registration, 和 native-counter registration. The parent restores the inherited mask in a `finally` inside that exception-catching scope. A pending signal therefore reaches cleanup after the child has been registered.

The child pre-exec function establishes its process group 和 resource limits, resets the two handlers to defaults, 和 restores the inherited mask before executing Lean/checker. The temporary parent launch mask consequently does not persist into the native executable.

Existing unconditional process-group kill/reap attempts, control-error rejection, first-failure stopping, 和 target-byte preservation remain intact. The inspected diff changes no proof source, dependency import, endpoint, runtime identity, resource limit, or verification ordering. Review method: source diff inspection; native/signal probes:0.

## Activation delta: PASS

The corrected script checks the exact held pins, workflow, runner, 和 publication-manifest hashes before mutation. It preserves the three old metadata files in a fresh `activation_history` directory.

The earlier concrete defects are resolved:

- `publication.workflow_installation.sha256` now receives the actual changed workflow digest. Its existing source-packet path 和 installed repository path are explicitly checked.
- Initial publication-manifest SHA256 is guarded, including its repository-path metadata.
- `publication.status` becomes `SOURCE_ONLY_RELEASED_PENDING_NATIVE`; `pins.remaining_execution_blocker` records pending actual execution without continuing to claim an unresolved coordination hold.
- `only_changed_packet_files` records `pins.json`, `workflow.yml.txt`, 和 `PUBLICATION_FILES.json`.

The activation keeps the exact reviewed push branch `research/serotine58-returned-twelve-verify-20261224` 和 the two filters `.github/workflows/serotine58-returned-twelve-hosted.yml` / `research/checkpoints/serotine58-returned-twelve/hosted/**`, retaining manual dispatch. It changes the hold/reference/workflow pin 和 corresponding publication metadata. Other listed payload bytes are checked unchanged. The source/dependency/runtime/endpoint scope remains fixed.

The script validates the release-reference URL form; actual coordination-release provenance is supplied by root58, which records Serotine1432/1447 和 GitHub comment8044366455. This review introduces no further approval condition. Installed-workflow publication remains root-owned.

## Inspected evidence 和 boundary

`/tmp/p196-r58-la2tsyro/hosted_five_preflight_evidence04/receipt.json` records the exact inspected e861 runner/4cbd pins, `SOURCE_AND_DEPENDENCY_IDENTITY_ONLY_NO_NATIVE`,128 dependency pairs,28 requested endpoints, 和 zero native processes/compilations/replays/imported audits. This reviewer read that evidence without repeating preflight.

**Concrete result:** no remaining correctness defect found in the requested final deltas. Activation, remote ref changes, Lean compilation, official replay, 和 imported proof audits were not executed by this reviewer. Passing this control review does not establish the five mathematical sources or P196.
