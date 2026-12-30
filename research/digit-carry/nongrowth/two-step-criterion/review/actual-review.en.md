> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/serotine1-nongrowth/review/researcher11_actual_review.md). The [preserved original](researcher11_actual_review.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Actual.lean semantic source review

**Result: PASS_STATIC_SEMANTIC_SOURCE_REVIEW.** No mathematical specification defect identified in the inspected source. No new compiler or checker execution was performed.

## Artifact binding

- Source: `P196/Direct196Nongrowth/Actual.lean`, 5790 bytes.
- Source SHA256: `2beb5e41c1cad12aeeb2b430c6db7c41b186a68c5d15960b22f22d79c2857d69`.
- Object SHA256: `a1910825f66dd5d64283ec9669558c8e909d8d091992982689a953d78eb7cdf3`, 90104 bytes.
- Published main reference reported by coordinator: `a2f3ffb9b`.
- Exact local paths and verification receipt hashes: `researcher11_actual_review.json`.

## Canonical history and width

The source is `Lychrel196.orbit 196 t`, represented by canonical digits `d` at positive width `L`. Canonicality includes bounded decimal digits, a nonzero leading digit, and numeric equality with the ordinary orbit. Define

```lean
q0 := columnSum d L
q1 := nextColumns q0 L
q2 := nextColumns q1 L
```

The hypotheses are the three actual terminal carries `carry q0 L = 0`, `carry q1 L = 0`, and `carry q2 L = 0`. The first two give canonical digits for the actual states at `t + 1` and `t + 2` through `canonical_next_no_overflow`, retaining exactly `L`. The third permits `step_palindrome_iff_no_overflow` on the actual state at `t + 2`. The proof identifies both successors with the paired columns of their literal output digits. No independently chosen comparison word enters the argument.

Every local guard retains the original index `i` and reflected index `L - 1 - i`, for every `i < L`. The reflected carry comes from the same profile as its unreflected partner. Neither the true terminal carry nor a carry from a different time replaces an incoming carry.

## Both implications

`three_nongrowth_palindrome_iff_low` gives

```lean
Palindrome (orbit 196 (t + 3)) ↔ ∀ i, i < L → q2 i ≤ 9
```

by applying the existing natural-number palindrome criterion to the canonical state at `t + 2`. Its rewrites use the canonical value equality and the literal `q2` identity. The public `three_nongrowth_palindrome_iff` composes that equivalence with `two_nongrowth_small_iff` by `Iff.trans`. Consequently both implication directions are retained, with `DoubleLowGuard` evaluated at `q0 i` and the actual mirrored carry sums of `q0` and `q1`.

The derived forbidden-coefficient theorem correctly requires a witness in `{3, 8, 13, 18}` at a physical source position. It contradicts the accepted profile theorem; it does not manufacture the witness.

## Existing verification evidence

The inspected source SHA256 and object SHA256 match all three existing receipts: `actual-compile.json`, `actual-replay-corrected.json`, and `actual-import-audit.json`. Each records exit code 0. The corrected replay invokes `lean4checker P196.Direct196Nongrowth.Actual`. The import audit covers all four public endpoints and reports only `propext`, `Classical.choice`, and `Quot.sound`. The review source scan identified no `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe` token.

## Remaining mathematical scope

The equivalence is exact under the three nongrowth hypotheses. It does not establish that every eligible actual 196 source violates a guard, contains a forbidden coefficient, or excludes a first palindrome. An exclusion argument tied to the actual history remains necessary for a global conclusion. The current review introduces no new mathematical assertion requiring an additional formalization.
