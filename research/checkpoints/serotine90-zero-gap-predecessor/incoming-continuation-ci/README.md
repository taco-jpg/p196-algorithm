# P196 incoming continuation CI

Status: NOT_EXECUTED_NOT_DEPLOYED. Preparation native invocations: 0.
Root owns activation after independent review.
Claim: f1p196-r179-canonical164-fourth-modularwitness-first-native.
Root's designated activation parent: ccf9b6a0642dad6089c0909786f383ab3d2bed81.

## Exact target sequence

| Order | Module | Source | Imported audit |
|---|---|---|---|
| 1 | Earlier000OneSixFourActual196 | 066b201f91baf1bd4a2b16d8208ce4440ab515b5 | 11dd39fee81e6be155a586e2ac7809296764892f |
| 2 | Earlier000OneSixFourFourth | 2a116bd2160518e8f584bdc4ad69204a6c7c3101 | 5b9eb22b367493c80bebf29e983ca424135f65db |
| 3 | Earlier000ModularPhysicalWitness | f14910f9d9a6df758a5445052f4fb5a0a6c031ca | cf1b84e6dc34a8577509cb6400733ef4bbb6a18b |

All module names above use prefix P196.Direct196Nongrowth.
The fourth source is the repaired 2a116 version.
Each target receives one compilation, one official same-object replay, one complete imported audit. Required axiom endpoint counts are 1, 2, 10, with every endpoint checked in compilation 和 audit. Accepted providers are never recompiled or replayed. Old000 suppliers are excluded from this batch.

## Accepted artifact custody

Donor run 52452017383, job 162260189812, commit 9fe31c1a11689d73e172cfe4493fd3580f2b3afb.
Artifact 18116591006, p196-prefix-only-52452017383-1, 207192090 bytes.
Artifact digest: sha256:b77f8001e4c620852a6e3fb0c86fb84439b561e767942cd2b7ea24fd4f763122.
Exact original RESULT: Git 7721677df495bf10297e62b948b94be27ead10b3, 8957 bytes, SHA-256 672100dbce7b4ccfee681f72ab1413ed98d0e4e534762e7771110cffc02d5020.

The workflow uses actions/download-artifact@v4 with artifact-ids, run-id, github-token, repository 和 merge-multiple:true. The runner then authenticates GitHub artifact metadata, exact original RESULT, original checker/stage observations, the four-object closure 和 each selected file. Original PROVIDERS, RESULT, STAGES, CHECKER, SHA256SUMS, template manifest 和 stage logs are preserved byte-for-byte under prior-run. Original timestamps remain unchanged. New observations receive actual UTC/unix timestamps.

| Accepted object | Bytes | SHA-256 |
|---|---:|---|
| P196.Foundations.LychrelDigitSums | 13922984 | a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4 |
| P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction | 967728 | d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92 |
| Earlier000OneSixFourIncoming | 286944 | 0d25bbda04be363dc91284a5226ebdfb47484097811583283dc032dafd4302ca |
| Earlier000TenFourteenNineIncoming | 409000 | 00955e12c3562add5753eb25cf8f2dcffd9463ba36a8d797440f7a08e05fa401 |

All P196 objects share one LEAN_PATH root. Accepted objects are copied read-only 和 repeatedly authenticated. A new target joins the protected closure after its full three-stage success.

## Exact checker 和 pinned runtime

Toolchain: leanprover/lean4:v4.19.0.
Expected version: Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release).

The elan bootstrap must match the first run's observed SHA-256:
4e745b036b1b79a11c88efd607032cf10bf81ed51eada7a8428078975cb26727.
Std comes from the precompiled pinned release. The newly observed Lean/Std identities are recorded without claiming an unobserved historical byte identity.

The official checker binary is restored verbatim from runtime/lean4checker:
154840392 bytes; Git a7fa18115acdb60eb49cd24ca18c66b7f6222b4d;
SHA-256 4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9.
Its official source pin remains e11f65c651edd58d68ba260015d2bfde5102cd7f.

The copied checker is explicitly chmod 0755 because artifact downloads discard executable mode. Every byte is reauthenticated. Checker rebuilds: 0. Each replay explicitly names one new module; --fresh is absent.

## Durable publication

Permissions: actions:read 和 contents:write. Checkout credentials are not persisted. Token variables are removed from native subprocess environments.

The API client permits POST exclusively to /repos/taco-jpg/p196-algorithm/git/blobs. GET is restricted to the pinned artifact metadata 和 Git blobs. There are no commit, tree, ref, dispatch or rerun mutations.

Before new native compilation, the runner publishes the exact accepted raw objects:

- Earlier000OneSixFourIncoming → 8ea946ca34822483c6f8f4e5a7c368f2c5bf4bea.
- Earlier000TenFourteenNineIncoming → b7b4fd4d7891d80828490eda579906b74e67ce09.

Their total size is below 700 KB; compression is unnecessary. Each POST is followed by complete GET/base64 readback with byte length, SHA-256, Git identity 和 exact byte comparison. Each successful copy is checkpointed immediately. Their custody manifest is published as a third Git blob; its receipt is separate to avoid self-reference. Object/manifest SHAs appear in RESULT 和 log output.

Root attaches these blobs to the research branch. The runner creates no refs or commits. Automatic publication is restricted to the accepted pair plus custody manifest. Newly accepted target objects remain in the always-uploaded evidence.

## First failure 和 evidence

Each native stage has a 210-second wall, 180-second CPU 和 8-GiB address-space limit. Setup commands have a 900-second wall limit; the job limit is 50 minutes.

Stage intent is saved before execution. Combined output streams directly to a file. Return code, timeout, elapsed/resource observations 和 actual timestamps are recorded. The runner stops at the first failure; it performs no native retry or source repair. Partial failure output 和 objects remain evidence but are never labeled accepted.

All three exact source/audit pairs are saved before first compilation. Original prior-run observations remain distinct from new observations. The always() upload preserves the completed stages 和 first failed body.

## File placement 和 preparation

Checkpoint directory:
research/checkpoints/serotine90-zero-gap-predecessor/incoming-continuation-ci/

Runtime files: IncomingContinuationNative.py, Manifest.json, PriorAcceptance.json, PriorJob.log.
Inactive workflow: Workflow.yml.TEMPLATE.
Future active workflow path: .github/workflows/serotine90-incoming-continuation.yml.

The workflow authenticates runner/input Git identities, checkout commit, branch 和 repository before execution. It triggers solely on its own future workflow path in the existing research branch. Preparation creates no active YAML or branch change.

Official actions/download-artifact@v4 README was read for cross-run inputs, artifact IDs, destination layout 和 permission loss. The complete first job log 和 exact RESULT were read without replay. Independent static review belongs to /root/canonical_predecessors.

Native execution, Python execution, activation, branch/ref/commit mutation 和 accepted-provider replay during this preparation: all 0. P196 remains unresolved.
