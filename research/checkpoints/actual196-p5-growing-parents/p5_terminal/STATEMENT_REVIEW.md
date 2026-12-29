# Independent statement review: terminal prefix obstruction

Reviewer role: `/root/research_intake`, independent static specification reviewer for researcher530. Author role: `/root/lean_environment`. This role attribution binds the exact source below; it is not a cryptographic signature.

**Verdict: accepted.** Both predecessor modes, short physical widths, the two-step composition, and numeric age transport are covered. No specification problem was found. The reviewer executed zero compiler, provider, checker, inverse-search, or rank-computation runs.

Reviewed source: `sources/P196/Direct196Nongrowth/ThreeTwelveFiveObstruction.lean`, 10645 bytes, SHA256 `d7e8a77baf667f7f0548a11883d241fad3ab1c80d4f154dc682a4f4a397599b7`, Git blob `85116ade566a6a212188a21ece99a96362b73f9d`.

Namespace: `P196.Direct196Nongrowth.ThreeTwelveFiveObstruction`.

## One-step terminal exclusion: both modes

`no_output_prefix_one_sixteen_two` assumes only a supplied `Admissible N q` and excludes

```lean
Prefix (nextColumns q N) (nextWidth q N) 1 16 2
```

There is no hidden growing or nongrowing hypothesis. Terminal carry0 uses the established positive outer-column bound `nextColumns q N 0≥2`, contradicting the target1. The alternative terminal carry is proved to equal1 from the binary carry bound. In that mode, `overflow_outer_one_second_le_ten` forces the second emitted column to be at most10, contradicting target16.

The helper derives `q0=10` from the actual growing outer equation and positive admissible outer coefficient. Its delayed high digit is bounded by1 using the same actual reflected carry; adding the next decimal output digit gives the bound10. Thus the obstruction is not restricted to one guessed carry assignment.

## Exact inverse for `[3,12,5]`

`prefix_three_twelve_five_inverse` retains the same supplied `q,N` and its actual next word. It first proves terminal carry0 by eliminating the complete growing case. That growing case forces `q0=12,c1=1`, then `q1=18,c2=1,b1=1`; the third column equation contradicts the actual third low-carry recurrence.

The remaining nongrowing calculation yields exactly

```lean
carry q N=0 ∧ Prefix q N 1 16 2 ∧
carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=0 ∧
backCarry q N 1=1 ∧ backCarry q N 2=0 ∧ backCarry q N 3=0
```

The low carry profile010 and reflected profile100 belong to that same complete actual source. No separate fringe witness, free replacement row, saved rank, or source occurrence assumption is introduced.

For both target prefixes, the reused `input_width_ge_four` theorem derives `N≥4` from the actual admissible output symmetry and the unequal target coefficients. It handles output widths3–4 instead of assuming them away. All scalar accesses through index2 and carries through index3 therefore lie within the actual source width. No unguarded reflected-index subtraction is used.

## Exact two-step obstruction

`no_two_step_prefix_three_twelve_five` applies admissibility preservation to the actual first update `(nextWidth q N,nextColumns q N)`. The inverse theorem then turns a proposed second-step `[3,12,5]` prefix into a first-step `[1,16,2]` prefix of that same first update. The one-step terminal exclusion gives the contradiction.

The conclusion is exactly `¬ Prefix (iterPairs q N 2).2 (iterPairs q N 2).1 3 12 5`, for every supplied admissible initial word. Both update widths remain the actual dynamic widths; no fixed-width approximation or additional mode restriction is imposed.

## Numeric wrapper and ages

`numeric_after_two_no_three_twelve_five` retains the supplied canonical terminal digits `d` and width `L` at `orbit n t`. Its explicit premises include `0<n` and `2≤t`; its conclusion excludes `Prefix (columnSum d L) L 3 12 5` for that same row.

The private two-step bridge chooses a canonical initial representation only to invoke the established iteration semantics. The supplied terminal representation is preserved through `represented_prefix_iff` and canonical uniqueness. It is not replaced with a convenient terminal witness.

For arbitrary eligible age, the proof uses the exact identity `t-2+2=t`, justified by `2≤t`, and the established orbit-addition law. The shifted seed is `orbit n (t-2)`; its positivity follows from the explicit positive original seed. The same supplied `d,L` are transported to this shifted two-step orbit. Saturating subtraction therefore cannot collapse the required two steps.

The numeric theorem excludes ages at least2. It does not exclude age0 or age1. A longer backward-chain application must establish this age guard for its `[3,12,5]` row; in particular, a row placed at original age `t-3` needs that original index to satisfy `t-3≥2`.

## Existing verification evidence

Existing author receipts were read directly:

| Stage | Receipt | Exit | Elapsed seconds |
| --- | --- | ---: | ---: |
| Compile | `compile01.json` | 0 | 4.998519414002658 |
| Same-object kernel replay | `checker01.json` | 0 | 3.4800008320016786 |
| Imported expanded audit | `audit01.json` | 0 | 0.9213435510027921 |

The object SHA256 is `12e3e41d1641aae06729ba06d9f1a9b69008e660fe0bad291ef68b6564abc340`; checker and audit receipts retain equal before/after object identities. Source axiom output uses only `propext` and `Quot.sound` for the first two public endpoints, and only `propext`, `Classical.choice`, and `Quot.sound` for the other three. This review did not rerun those stages.

This module establishes the stated terminal obstruction. It does not by itself prove that a P5 predecessor chain reaches that terminal prefix at an eligible age, discharge original-orbit early cases, close an original branch, or decide P196.
