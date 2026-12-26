# Verified Phase11 left-boundary prefix exclusion

P196 remains **UNDECIDED**. The original native execution verifies two conditional theorems in `P196.NeutralNineCap.EightBulkLeftBoundaryPrefixObstruction`. This publication preserves the original proof and its actual build, kernel replay, imported-axiom audit, and dependency evidence. It performs no new compilation or replay.

## Mathematical result

For every natural `k > 0` and family `R : Nat → List Nat` satisfying `EightBulkMass.ReturningRightCaps (304*k) R`, there is no list `T` with `R 11 = [4,5,10] ++ T`.

The coordinate formulation additionally assumes `3 <= (R 0).length` and excludes complete-row cells 8, 9, 10 simultaneously equal to 4, 5, 10 at Phase11. The list-prefix formulation derives the required width from the prefix and the already accepted periodic-width theorem.

Exact theorem names:

- `NeutralNineCap.EightBulkLeftBoundaryPrefixObstruction.returning_phase_eleven_first_three_not_4_5_10`
- `NeutralNineCap.EightBulkLeftBoundaryPrefixObstruction.returning_phase_eleven_prefix_4_5_10_impossible`

The original Lean implementation is [EightBulkLeftBoundaryPrefixObstruction.lean](EightBulkLeftBoundaryPrefixObstruction.lean). Its source-only header is preserved from before the native execution; the later verification is documented here and in [LEFT_NATIVE_PROOF_AUDIT.json](LEFT_NATIVE_PROOF_AUDIT.json).

## Why the exclusion holds

The argument uses the actual complete-row transitions at edges11,12,13, each with zero crop. It does not introduce an arbitrary projected boundary or a second history. Starting from the assumed first three Phase11 cap coefficients 4,5,10, the accepted forward and reverse carry equations force the first two Phase12 cap coefficients to9,11. The next actual edge forces the first Phase13 coefficient to10 and its reverse inlet to1. Applying the odd edge13 equation at the final fixed bulk cell then forces its next value to1, while the fixed bulk gives0. This is the contradiction formalized by the source.

## Original verification

| Stage | Exit | Wall seconds |
|---|---:|---:|
| Strict Lean4.19.0 compilation, one thread, warnings as errors | 0 | 1.376533640 |
| Official lean4checker replay of that same object | 0 | 0.273008470 |
| Import-only audit of both theorem axioms | 0 | 0.223615893 |

Both endpoints report exactly `propext` and `Quot.sound`. The object is unchanged across compilation, replay and audit. The original622 accepted source/object records match completely; the transitive project import closure consists of exactly100 unchanged records. Existing accepted pairs were neither compiled nor replayed.

Original run: https://github.com/taco-jpg/p196-algorithm/actions/runs/52008433118

The hosted execution head is `cd6a1ce5cbb57bd4d3397cceb80ffc5902fa1f20`. Its actual frozen source is commit `7b2510496bc5d989fc9720e6ba1ae1a4e373f216`, tree `fb4786f08d78ff3e61e61f4afc4e0e8e479ff5a5`. The source SHA256 is `e9f64eeabf80c86dffffac4018327bfc6e4e36c8e6ab3dafd869c9306be64a03`; the original object SHA256 is `a942cc2cb3eb0d638f456e3ac6ffe40613cf8ae1df25ec0a0c6ddaa32f401b07`.

## Preserved evidence and intake boundary

The successful saved-parts recovery run52017237462/job160833027634 uses the27 already-preserved Git parts. It performs zero original artifact/log acquisitions and zero proof or intake calls. Its receipt1cf6b908dbe9f4c402350ae2721aace94c5c447d binds1985 files. The original gate manifest's1783 members are all present:1780 direct files and3 exact opaque part representations. The complete output tree is independently reconstructed by canonical Git hashing.

The original evidence is rooted at `reports/research/EightPrefixCertificateNative/e8-native-scalar-moving622-leftboundary01-52008433118/`. Both original native archives, all earlier Left collector logs, and this recovery's original job log are permanently consumed and must not be acquired again.

Separate fixed622 result intake remains pending. The already admitted suffix623 map is not changed; a Left-only result cohort from622 must be kept distinct before a compatible union. Physical canonical acceptance remains42 modules/94 endpoints until that integration. The two theorems themselves have passed their original strict native verification and may be used with their exact stated hypotheses.

This result excludes one Phase11 prefix. It does not establish a physical cap, an original196 entry, a First228 witness, a global no-return theorem, or a P196 verdict.
