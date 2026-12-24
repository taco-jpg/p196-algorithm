> Current completed work: **13 checked modules / 43 endpoints**. See [LATEST.json](LATEST.json) and the exact per-module receipts. The five-module description below is retained from the earlier checkpoint; expanded aggregate documentation is being finalized. P196 remains unresolved.

# Actual196 checked global frontier checkpoint

**P196 remains unresolved.** Five source-bound checkpoint modules contain 19 public endpoints. Each target compiled with pinned Lean 4.19.0, passed official same-object kernel replay, 和 passed an imported endpoint axiom audit. The aggregate record is [checked-five-module-manifest.json](verification/checked-five-module-manifest.json).

The published sources use .lean.txt paths outside the active main Lean build. These checked checkpoint results do not constitute a canonical full-build acceptance or a proof of the original conjecture. Original command paths in historical receipts remain unchanged.

## Checked modules

| Module | Public endpoints | Exact scope |
| --- | ---: | --- |
| [Actual](P196/Direct196Nongrowth/Actual.lean.txt) | 4 | Necessary two-addition profiles, exact three-addition palindrome criterion, 和 conditional coefficient exclusions on one actual ordinary196 history. |
| [FirstHitReduction](P196/Direct196Nongrowth/FirstHitReduction.lean.txt) | 4 | Exhaustive first-hit reduction with predecessor time t>=110, final nongrowth, or the accepted reduced overflow A/B alternatives. |
| [LastGrowthWindow](P196/Direct196Nongrowth/LastGrowthWindow.lean.txt) | 2 | Latest actual overflowing source at time t-k, with 1<=k<=4, when the current source has final carry zero. |
| [GlobalFrontier](P196/Direct196Nongrowth/GlobalFrontier.lean.txt) | 5 | One fixed-width ordinary nongrowth segment after that last growth, retaining the exact global first-hit frontier. |
| [ProfiledFrontier](P196/Direct196Nongrowth/ProfiledFrontier.lean.txt) | 4 | Earlier high-coefficient witnesses, final all-low coefficients, 和 checked two-/three-addition profiles on the same segment. |

## Exact same-width global result

A hypothetical first palindrome occurs at ordinary time t+1, with no palindrome at any s<=t. The reused inclusive finite110 result forces t>=110. Canonical digits d at time t have physical width L.

If the final addition overflows, the frontier preserves the existing NonfullA or RemainingB alternative, including the same actual predecessor time t-1 和 all retained width/follower/parity constraints.

If the final addition does not grow, every coefficient of columnSum d L is at most nine. The most recent overflowing source is at t-k for some 1<=k<=4. Its immediate successor at t-k+1 starts one literal nongrowth segment with canonical digits e at width L:

| Local index | Ordinary time | Meaning |
| --- | --- | --- |
| 0 | t-k+1 | Canonical start e at the final width L. |
| j, 0<=j<k | t-k+1+j | Actual source with final carry zero. |
| k-1 | t | Complete pair-sum word equals the supplied source columnSum d L. |
| k | t+1 | Ordinary value after exactly k nongrowth additions; the hypothetical first palindrome. |

Every local state through k has width L. The fixed-width equality is derived using actual width updates 和 canonical uniqueness. The preceding growth from source t-k is separate from these k nongrowth additions. Every canonical representation at every later source time through t has final carry zero. No unrelated predecessor, free carry choice, or independently selected intermediate word is introduced.

## First-hit profiles on that segment

For every earlier local source j<k-1, ProfiledFrontier proves that some coefficient is at least ten. The witness may be a different column for each j. An all-low source there would produce an earlier palindrome at time t-k+1+j+1<=t. At the final source k-1, every coefficient is at most nine. For k=1 the earlier-high condition is empty.

For k=2, the existing LowSource/LowGuard restriction applies to the same canonical start. For k=3, the exact DoubleLowGuard criterion retains the sum s of the two mirrored incoming carries at the initial source 和 the corresponding sum u at its literal successor:

| Initial coefficient a mod5 | Exact DoubleLowGuard condition |
| --- | --- |
| 0 | Always. |
| 1 | 2s+u<=5. |
| 2 | s=0 和 u<=1. |
| 3 | Impossible. |
| 4 | s=2, or s=1 和 u>=1. |

The three-addition necessary projection also excludes source coefficients 3,8,13,18. Their occurrence rejects that particular specified history. The global frontier does not assert that every remaining history contains such a coefficient.

## Unexcluded branches 和 draft

The final overflow NonfullA/RemainingB alternatives remain unexcluded. The final nongrowth cases k=1,2,3,4 also remain open as actual first-hit possibilities subject to the stated constraints. No witness realizing a surviving branch is supplied.

[ActualFour.lean.txt](P196/Direct196Nongrowth/ActualFour.lean.txt) is an unaccepted draft. Its TripleProfiles dependency requires acceptance of the upstream three-layer result; the draft is excluded from the five-module/19-endpoint checked set. The checked k=4 frontier currently retains complete structural high/low witnesses without claiming a new four-addition scalar classification.

## Dependency closure 和 historical receipt status

The source baseline is b22aec9e3fb24a372f956535e3ce1804ea1648ae. The exact upstream Scalar/Profiles/Double/DoubleProfiles checkpoint is published at commit 47acf2bdf443d84f8ba7bb4960ad210441a4765a. Its manifest, four source/object pairs, all archive members, 和 41 manifest-listed file identities were independently checked.

The original actual-compile.json status TARGET_COMPILE_OBSERVED_EXIT_0_DEPENDENCY_BINDING_IN_PROGRESS records the state at that earlier compilation. It is preserved unchanged. The later upstream acceptance, the independent review with SHA256 77278c1e3760be00c53267581d05be002d4e1ce4f356eb417b5c746593ec356c, 和 the resolved foundation identity supersede its pending dependency status. This aggregate records that later resolution without rewriting historical evidence.

The unchanged foundational source has SHA256 ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57; its accepted object has SHA256 a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4. The exact accepted replay key is 24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7. Both the original A6 ledger 和 original full92af report bind that key. The full92af report SHA256 is 8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d, at source commit 92af573a93dc23479019fd189ca711318fb086a1.

A6 did not freshly select the foundation in its changed gate. This is exact historical dependency reuse. Preserved killed cache rebuilds 和 the first PATH-related target replay failure are not credited as successful checks; the corrected same-object replay is separately retained.

All imported endpoint audits use only propext, Classical.choice, 和 Quot.sound. Failed source variants, diagnostics, original commands, actual exits, source/object hashes, 和 logs remain in verification/. The independent semantic reviews remain separate from the proof execution evidence.

## Remaining mathematical obligation

A resolution still requires excluding every actual first-hit record of the exhaustive frontier, or exhibiting an actual palindrome. The checked reductions, exact profiles, 和 latest-growth structure do not supply that resolution.
