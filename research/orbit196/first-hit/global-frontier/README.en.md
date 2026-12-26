> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/serotine11-first-hit/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Actual196 checked global frontier checkpoint

**P196 remains unresolved.** The current checked checkpoint contains13 target modules and 43 imported-audited public endpoints. Every counted target passed compilation, official same-object kernel replay, and a separate imported axiom audit. See [checked-current-manifest.json](verification/checked-current-manifest.json). No native stages were rerun during this metadata assembly.

The published sources use .lean.txt paths outside the active main Lean build. These checked checkpoint results do not constitute a canonical full-build acceptance or a proof of the original conjecture. Original command paths in historical receipts remain unchanged.

## Checked modules

| Module | Audited endpoints | Scope |
| --- | ---: | --- |
| [Actual](P196/Direct196Nongrowth/Actual.lean.txt) | 4 | Source-bound checkpoint result; no P196 verdict. |
| [FirstHitReduction](P196/Direct196Nongrowth/FirstHitReduction.lean.txt) | 4 | Source-bound checkpoint result; no P196 verdict. |
| [LastGrowthWindow](P196/Direct196Nongrowth/LastGrowthWindow.lean.txt) | 2 | Source-bound checkpoint result; no P196 verdict. |
| [GlobalFrontier](P196/Direct196Nongrowth/GlobalFrontier.lean.txt) | 5 | Combined original-conjecture first-hit frontier with accepted reduced overflow A/B or a literal same-orbit last-growth/nongrowth segment. This supplies no branch impossibility or conjecture verdict. |
| [ProfiledFrontier](P196/Direct196Nongrowth/ProfiledFrontier.lean.txt) | 4 | Original-conjecture failure frontier strengthened with high-coefficient witnesses at every earlier literal nongrowth source, final all-low coefficients, and checked two-/three-addition actual profiles. The four-addition case retains structural witnesses. No branch impossibility or conjecture verdict. |
| [ActualTwo](P196/Direct196Nongrowth/ActualTwo.lean.txt) | 1 | Exact two-addition ordinary196 nongrowth palindrome iff all calculated LowGuard predicates. Existing scalar image classification and actual-column bridge are reused. No existence, first-hit exclusion, or conjecture verdict. |
| [FourEntry](P196/Direct196Nongrowth/FourEntry.lean.txt) | 2 | Physical same-history entry constraint: four nongrowth additions force starting outer coefficient1; the supplied preceding actual overflow has outer coefficient10, widthL-1, and emits exactly the canonical starting columns. Existing lower-width potential and overflow emission reused. No branch exclusion or conjecture verdict. |
| [OverflowEntryPrefix](P196/Direct196Nongrowth/OverflowEntryPrefix.lean.txt) | 3 | Complete actual overflowing source restriction: output[1,0,a,0] forces a=10 and source[10,9,0,0]; no assertion this prefix occurs on orbit196. |
| [FourEntryPrefix](P196/Direct196Nongrowth/FourEntryPrefix.lean.txt) | 2 | SAME actual late orbit196 four-addition nongrowth run: with actual incoming overflow at t-4 and t>=110, zero start coefficients at positions1 and3 force coefficient2=10 and the actual predecessor prefix10,9,0,0. No assertion that these zeros occur, no branch exclusion, and no conjecture verdict. |
| [IncomingFourControl](P196/Direct196Nongrowth/IncomingFourControl.lean.txt) | 9 | Concrete different-seed first-hit5 reverse-and-add controls. The wide trace has actual carry clock10000, canonical widths34,35,35,35,35,35, matches actual196 modulo99 at112..117, and satisfies both coarse196 width bounds there. No actual196 membership or P196 verdict. |
| [TripleProfiles](P196/Direct196Nongrowth/TripleProfiles.lean.txt) | 1 | Researcher1 mathematical source; root11 handoff gate only. |
| [ActualFour](P196/Direct196Nongrowth/ActualFour.lean.txt) | 2 | Checked checkpoint endpoint only; no conjecture verdict or unconditional first-hit branch exclusion. |
| [FullProfiledFrontier](P196/Direct196Nongrowth/FullProfiledFrontier.lean.txt) | 4 | Checked checkpoint endpoint only; no conjecture verdict or unconditional first-hit branch exclusion. |

## Exact same-width global result

A hypothetical first palindrome occurs at ordinary time t+1, with no palindrome at any s<=t. The reused inclusive finite110 result forces t>=110. Canonical digits d at time t have physical width L.

If the final addition overflows, the frontier preserves the existing NonfullA or RemainingB alternative, including the same actual predecessor time t-1 and all retained width/follower/parity constraints.

If the final addition does not grow, every coefficient of columnSum d L is at most nine. The most recent overflowing source is at t-k for some 1<=k<=4. Its immediate successor at t-k+1 starts one literal nongrowth segment with canonical digits e at width L:

| Local index | Ordinary time | Meaning |
| --- | --- | --- |
| 0 | t-k+1 | Canonical start e at the final width L. |
| j, 0<=j<k | t-k+1+j | Actual source with final carry zero. |
| k-1 | t | Complete pair-sum word equals the supplied source columnSum d L. |
| k | t+1 | Ordinary value after exactly k nongrowth additions; the hypothetical first palindrome. |

Every local state through k has width L. The fixed-width equality is derived using actual width updates and canonical uniqueness. The preceding growth from source t-k is separate from these k nongrowth additions. Every canonical representation at every later source time through t has final carry zero. No unrelated predecessor, free carry choice, or independently selected intermediate word is introduced.

## First-hit profiles on that segment

For every earlier local source j<k-1, ProfiledFrontier proves that some coefficient is at least ten. The witness may be a different column for each j. An all-low source there would produce an earlier palindrome at time t-k+1+j+1<=t. At the final source k-1, every coefficient is at most nine. For k=1 the earlier-high condition is empty.

For k=2, the existing LowSource/LowGuard restriction applies to the same canonical start. For k=3, the exact DoubleLowGuard criterion retains the sum s of the two mirrored incoming carries at the initial source and the corresponding sum u at its literal successor:

| Initial coefficient a mod5 | Exact DoubleLowGuard condition |
| --- | --- |
| 0 | Always. |
| 1 | 2s+u<=5. |
| 2 | s=0 and u<=1. |
| 3 | Impossible. |
| 4 | s=2, or s=1 and u>=1. |

The three-addition necessary projection also excludes source coefficients 3,8,13,18. Their occurrence rejects that particular specified history. The global frontier does not assert that every remaining history contains such a coefficient.

## Newly accepted exact criteria and physical entry constraints

ActualTwo now supplies the exact two-addition palindrome iff all calculated LowGuard predicates. ActualFour now supplies the exact four-addition palindrome iff all calculated TripleLowGuard predicates, retaining all four actual zero-carry hypotheses. FullProfiledFrontier proves an exact terminal iff for k=1,2,3,4 at the same canonical e,L; its FullProfiledRun embeds ProfiledRun unchanged, including every earlier high-coefficient witness.

TripleProfiles is mathematical work transferred from Serotine researcher1. Researcher11 performed only its accepted handoff gate. The separately reused accepted Triple scalar module at commit95f9e022168988a7000d9f2a4f1c32d2cd621673 is a dependency, not an additional new target in the13-module count.

FourEntry proves that four nongrowth additions force the starting outer coefficient to1. The same actual preceding overflow has outer10, widthL-1, and complete emitted-column agreement with that starting word. OverflowEntryPrefix proves that an admissible overflowing output prefix[1,0,a,0] forces a=10 and source prefix[10,9,0,0]. FourEntryPrefix attaches this restriction to the same actual late196 four-addition run. These are conditional entry exclusions; no required occurrence of the zero positions or global branch exclusion is asserted.

IncomingFourControl now passed all three gates and 9 imported endpoint audits. Its different-seed finite controls first reach a palindrome after5 additions, with one growth followed by four nongrowth additions. The wide control has canonical width34 initially and 35 afterward, satisfies the stated coarse actual196 width inequalities, and matches modulo99, hence modulo9 and 11, at the stated comparison clocks112 through117. It does not identify either control with the actual196 orbit. These controls show that those coarse constraints alone do not exclude the displayed behavior.

The final overflow A/B alternatives and the actual nongrowth first-hit alternatives remain unexcluded globally. All earlier pending-state receipts remain unchanged as historical evidence; successful later receipts now establish the accepted targets above.

## Dependency closure and historical receipt status

The source baseline is b22aec9e3fb24a372f956535e3ce1804ea1648ae. The exact upstream Scalar/Profiles/Double/DoubleProfiles checkpoint is published at commit 47acf2bdf443d84f8ba7bb4960ad210441a4765a. Its manifest, four source/object pairs, all archive members, and 41 manifest-listed file identities were independently checked.

The original actual-compile.json status TARGET_COMPILE_OBSERVED_EXIT_0_DEPENDENCY_BINDING_IN_PROGRESS records the state at that earlier compilation. It is preserved unchanged. The later upstream acceptance, the independent review with SHA256 77278c1e3760be00c53267581d05be002d4e1ce4f356eb417b5c746593ec356c, and the resolved foundation identity supersede its pending dependency status. This aggregate records that later resolution without rewriting historical evidence.

The unchanged foundational source has SHA256 ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57; its accepted object has SHA256 a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4. The exact accepted replay key is 24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7. Both the original A6 ledger and original full92af report bind that key. The full92af report SHA256 is 8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d, at source commit 92af573a93dc23479019fd189ca711318fb086a1.

A6 did not freshly select the foundation in its changed gate. This is exact historical dependency reuse. Preserved killed cache rebuilds and the first PATH-related target replay failure are not credited as successful checks; the corrected same-object replay is separately retained.

All imported endpoint audits use only propext, Classical.choice, and Quot.sound. Failed source variants, diagnostics, original commands, actual exits, source/object hashes, and logs remain in verification/. The independent semantic reviews remain separate from the proof execution evidence.

## Remaining mathematical obligation

A resolution still requires excluding every actual first-hit record of the exhaustive frontier, or exhibiting an actual palindrome. The checked reductions, exact profiles, and latest-growth structure do not supply that resolution.

## Current snapshot and object recovery

The immutable five-module manifest retains its earlier19-endpoint snapshot. Read the [English version of its historical README](verification/README-five-module-2c33f4722b2321cb60a11c9736c17dddbe0c92586068e879d6b996b5502ca8a8.en.md); the [exact original](verification/README-five-module-2c33f4722b2321cb60a11c9736c17dddbe0c92586068e879d6b996b5502ca8a8.md) remains available for manifest verification. The current aggregate records13 checked targets and 43 audited endpoints. Source-bound static reviews remain distinct from compiler/replay/audit evidence.

[checked_objects_20261224.zip](checked_objects_20261224.zip) preserves13 exact checked target objects for reset recovery. It is1181005 bytes, SHA2569ae6ebf0a573ca5fdf854875a43329e364cd67a590dcad2e7ca73dd89c377d05, Git bloba40925fba6af9b4e72c16e27f80b3ba26d55e496. [The archive receipt](verification/checked-objects-archive.json) binds every source/object pair and archive identity.
