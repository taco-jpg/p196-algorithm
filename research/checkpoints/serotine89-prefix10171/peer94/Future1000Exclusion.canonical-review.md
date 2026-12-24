# Future1000Exclusion: canonical/numeric join review

**Status: source-only static review. No concrete gap found in the four assigned wrappers. No new Lean acceptance is asserted.**

Reviewed exact Git blob `695d46e5dccae1d38172b9719a80c57dcfada9c7`, source SHA256 `d384946191bd0b0ddc29258e78f93ef9a2b539ab2fab92ef2e3f4c1e088a414a` (11,537 bytes).

## Scope

Only these endpoints in `Direct196TenSeventeenOne.Future1000Exclusion` were reviewed:

- `canonical_after_six_fourth_not_eight`
- `canonical_after_six_future1000_excludes_palindrome`
- `actual196_after_six_future1000_excludes_palindrome`
- `actual196_future1000_excludes_palindrome`

The first `iterPairs` theorem 和 the `FutureFourth` producer proofs remain with their separately assigned reviewers. Existing Foundation/PrefixObstruction proofs were not rerun or reproved.

## Original canonical binding

The earlier source is exactly `orbit n (s - 6)`. Its positivity comes from the accepted `orbit_positive`, using the explicit hypothesis `0 < n`. The accepted `canonical_exists` then supplies a complete canonical representation of that same earlier integer.

`iterPairs_representation` produces a canonical representation after six actual transitions, together with equality of every physical pair coefficient below the sixth state's actual width. It does not supply merely a three-column prefix or an independently realizable word.

The accepted `orbit_add` has orientation

```lean
orbit n (a + b) = orbit (orbit n a) b
```

With `a = s - 6`, `b = 6`, 和 `6 ≤ s`, its left side becomes `orbit n s`. Taking `.symm` therefore supplies exactly the source's `hshift`. The subtraction identity is used only under `6 ≤ s`.

`represented_prefix_iff … .mpr hp` has the correct direction: the supplied target canonical representation transfers its prefix to the actual sixth `iterPairs` row. `canonical_columns_agree` then identifies the two actual widths 和 every physical coefficient of the same integer. The source does not equate irrelevant infinite tails.

The fourth coefficient is physical. `prefix_width_ge_five` applies because `10 ≠ 1` 和 `17 ≠ 1`, giving `5 ≤ L`. Together with the width equality this establishes index `3` below both widths. The equality

```lean
(hr6 3 hi).symm.trans (hcols 3 hi)
```

therefore has the required orientation from the sixth `iterPairs` coefficient to `columnSum d L 3`. Both alternatives, equality to `8` 和 equality to `17`, transfer correctly.

## Future clock 和 target time

The hypotheses retain the original chronological clock:

| Source time | Complete pairword | Width | Outgoing terminal carry |
| --- | --- | --- | --- |
| `s` | `q0 = columnSum d L` | `L` | `1` |
| `s + 1` | `q1 = nextColumns q0 L` | `L + 1` | `0` |
| `s + 2` | `q2 = nextColumns q1 (L + 1)` | `L + 1` | `0` |
| `s + 3` | `q3 = nextColumns q2 (L + 1)` | `L + 1` | `0` |

The proposed palindrome is at `s + 4`. Rewriting that index as four successive additions of one, then unfolding `orbit`, gives four literal applications of the original `step` to `orbit n s`. This matches the accepted original `Incoming1000MaximalNine` interface pattern. There is no source/target time shift or normalized replacement in these wrappers.

The `FutureFourth.canonical1000_fourth_column` call receives this exact source, representation, prefix, four carries, 和 four-step palindrome. Its second projection is required to be the disjunction that the source fourth coefficient is `8` or `17`; the preceding canonical exclusion consumes precisely that disjunction. The producer's proof 和 exact exported interface are part of root's separate review.

## Actual196 endpoints 和 finite cutoff

The late actual196 endpoint is direct specialization to `n = 196`; the only new decidable fact is `0 < 196`.

The unrestricted-source-time actual196 endpoint splits on `6 ≤ s`. In the early branch, `s ≤ 5`, so `s + 4 ≤ 9 ≤ 100`. Applying the already accepted `no_palindrome_through_100` at `k = s + 4` is valid, including the boundary cases `s = 0` 和 `s = 5`. It performs no new orbit computation. No early branch uses the truncated expression `s - 6`.

## Dependency/status boundary

Inspected API sources match the supplied exact hashes: Foundation `ca5f4652…`, PrefixObstruction `16c980f7…`, 和 original Incoming1000MaximalNine `dc139459…`.

No concrete mathematical, indexing, equality-direction, or physical-binding gap was found in the assigned wrappers. Their acceptance remains conditional on successful Lean compilation/replay/audit of this module 和 its pending producer dependencies. The final statement remains restricted to prefix `(10,17,1)` with the actual future clock `1000`; it does not classify other prefixes or resolve P196.
