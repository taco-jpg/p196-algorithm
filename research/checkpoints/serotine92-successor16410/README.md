# Original successor prefix (1,6,4,10): finite verification checkpoint

Native status: unexecuted preparation. This checkpoint carries researcher10's original source 和 a finite verification controller. Mathematical credit remains researcher10; source/API review remains researcher18. P196 remains unresolved.

## Immutable source

- Original commit: `948a69306a991188a51ed39ea6db6d5d52b518cb`.
- [Original source](https://github.com/taco-jpg/p196-algorithm/blob/948a69306a991188a51ed39ea6db6d5d52b518cb/research/checkpoints/serotine10-incoming1000-predecessor-20261224/sources/SuccessorPrefix16410.lean.txt).
- Git blob: `d4aadcdf3094d0e053f1dfb3a9489e4a7dfe4dd4`; 6398 bytes.
- SHA256: `48edc4a11d6b3426be72a11f009f3d476891fd69501a8a2baf9a5722a060f7dd`.
- [Source/API review](https://github.com/taco-jpg/p196-algorithm/blob/948a69306a991188a51ed39ea6db6d5d52b518cb/research/checkpoints/serotine10-incoming1000-predecessor-20261224/successor16410-review-r18.json).

Exact scope: an actual positive decimal successor of canonical width at least 5 with pair prefix (1,6,4,10) has fifth pair coefficient at most 10. The predecessor-width-4 case retains the appended fifth overflow digit. The five imported examples reproduce the original public signatures.

## Controller contract

`gate-config.json` supplies the immutable source commit/path/blob, source SHA256/size, module, project, five exact endpoint names, 和 imported-audit SHA256. The controller checks the active source against the immutable original Git object. The comparison base is `d4982b5b054caa0bbbe40864c5596a0e57d27648`; the source module 和 its separate registry fragment are the complete Lean change scope.

Import intake authenticates the original 37e939 capsule SHA256 `2991615f49b52ae2e53d3c7f49d2319641d8d816d97f1756b75af25c734fc8c8`, then verifies all 66 payload records. It restores the 14 original Foundation/Prefix Lake companions 和 the actual original replay-ledger bytes. The original dependency-acceptance receipt is copied verbatim. Dependency source hashes, every restored companion, 和 replay keys are checked before 和 after the new target work. Import recovery/build/replay is absent.

A fresh official `lean4checker` clone must identify commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`, with `git diff --exit-code HEAD --` passing before build, after build, 和 after verification. The native sequence is the fresh target build, unchanged canonical `tools/verify.py --changed <base>`, 和 explicit imported statement/axiom audit. The canonical gate must report exactly 1 selected module, 1 fresh replay, 5 endpoint audits, 和 zero incomplete entries. Its second Lake invocation reuses the first build's identical target object/trace. Acceptance permits `propext`, `Classical.choice`, 和 `Quot.sound`.

## Evidence lifecycle

The finite workflow source 和 actual evidence are preserved at [0283c3b6](https://github.com/taco-jpg/p196-algorithm/commit/0283c3b6ba2d1cdf9d734097660cc3eaef14851d). Preparing an unreferenced commit does not activate it. The parent controller owns activation.

Commands retain raw output bytes, start/final receipts, timeouts, 和 outer exception tracebacks. Snapshot fetching, evidence collection, metadata checks, evidence publication, 和 final artifact upload use unconditional workflow steps. Corrected canonical historical fetching is reused from the preceding checkpoint. Publication stages the actual evidence directory 和 `research_catalog.OUTPUTS`; metadata failures still preserve the native evidence commit, then fail the job. The final artifact includes publication failures. The workflow never updates `main`, overwrites an advanced branch, or reports a changed-only gate as a full build.

Resource limits are 8 GiB virtual memory, one Lean thread, one replay worker, batch size 1, 和 20 minutes per native command. The workflow has a 50-minute bound. A failure or timeout remains unaccepted; actual files remain available for the authorized error repair.

A shared clock begins before checkout. Native commands stop by minute 30, metadata commands by minute 40, 和 publication commands by minute 45, reserving the final 5 workflow minutes for evidence upload. Git/setup output is captured in the evidence directory. Poststate receipts retain dependency/source/companion/checker comparisons after successful 和 failed native stages; the original command failure remains intact.
