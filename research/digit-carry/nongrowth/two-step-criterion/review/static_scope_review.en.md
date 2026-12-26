> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/serotine1-nongrowth/review/static_scope_review.md). The [preserved original](static_scope_review.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Static statement and scope review

Status: **PASS_STATIC_REVIEW**, bound to the exact source hashes in [static_scope_review.json](static_scope_review.json). Source baseline: `7249f86813d9ea1822f204f1fc1152342335431a`.

This record preserves the independent review by `/root/cap_obligation_audit`. The review used source inspection and exact source hashing. Compiler, official replay and imported-axiom evidence remain in [verification_manifest.json](../verification_manifest.json); this review performed no additional compilation, replay, or finite enumeration.

## Scalar statements

`Scalar.lean` correctly represents the bounded image

```text
image a l h = (a + l) % 10 + (a + h) % 10
```

The coefficient-nine rollover is represented explicitly in `LowGuard`. Under `a <= 18`, `l <= 1`, `h <= 1`, the condition characterizes an image at most nine. The resulting source alphabet is `0..4` or `9..14`.

`TwoSourceGuard` correctly characterizes membership of the first image in that source alphabet. Its two-layer consequence excludes original coefficients `3`, `8`, `13`, `18` when the second image is low. These are necessary restrictions under the stated hypotheses.

## Coherent profiles

`Profiles.lean` uses `DecimalDigits.carry q i` and the mirror carry `carry q (L - 1 - i)` from the same coefficient function. Source symmetry supplies equality of the mirrored source coefficients. The no-overflow premise selects the exact `nextColumns` branch used in the scalar identity.

The two-step theorem retains the literal first successor `nextColumns q L`, unchanged width `L`, and zero final carry for each update. It does not replace physical carries by independent witnesses. Valid positions satisfy `i < L`; the zero-width case is vacuous.

## Exact double-image criterion

For `s = l + h`, `t = u + v`, with the four carries individually at most one, `Double.lean` correctly characterizes `image (image a l h) u v <= 9`:

| `a % 5` | Exact condition |
|---|---|
| `0` | `True` |
| `1` | `2*s + t <= 5` |
| `2` | `s = 0` and `t <= 1` |
| `3` | `False` |
| `4` | `s = 2`, or `s = 1` and `1 <= t` |

The coefficient-nine specialization agrees: its first image is `18`, `9`, or `0` when `s` is `0`, `1`, or `2`, respectively.

## Exact double-profile lifting

`Direct196Nongrowth.two_nongrowth_small_iff` in `DoubleProfiles.lean` retains the same source, its literal successor, the same width, and both rounds of actual incoming carries. The first successor is bounded by eighteen and symmetric under the first no-overflow premise. Those facts provide the second-round scalar carry bounds. The proof applies the exact scalar iff pointwise, then uses the same `i < L` quantifier in both directions.

The resulting iff is an exact criterion for two coherent nongrowth updates to finish with every paired coefficient at most nine. It establishes a conditional structural restriction. Reachability from `196`, exclusion of every possible palindrome predecessor, and a complete orbit invariant remain outside the statements reviewed here.

## Reused Foundation object

[foundation_reuse.json](../foundation_reuse.json) records the recovered exact-object acceptance. The Foundation object and original Lake trace reproduce the accepted key from `docs/audit/active_full_92af_verification.json`. The direct source import is `Std`; the Foundation module has zero project imports. This is reuse of existing accepted mathematics.
