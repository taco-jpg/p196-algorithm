# Fifth-column exclusion with exact short crossings

## Status and artifacts

Lean draft pending the parent-owned canonical compile, official replay, and
axiom audit. The saved long closure was reused; no long predecessor closure
was recomputed in this lane.

- Lean destination: `lean/P196/Direct196Overflow/Prefix1011Fifth.lean`.
- Exact Lean blob: `fe56b9aae5973708ab4af09008ea250e7e4fca87`.
- Namespace: `Direct196Overflow.Prefix1011Fifth`.
- Sole direct import: `P196.Agent117P2641.Agent124PrefixR`.
- Data: `prefix1011_fifth_certificate.json`,
  blob `90171119adc853e7a3f51c6300341134c3cce4ca`.
- Short-completion script: `complete_prefix1011_short.py`,
  blob `7ee86c0834e5b4cda5c9a0f0526996c74e28c98e`.
- Exact reused long-data SHA256:
  `c031fa01b48de1fd4e939d446e898b2b7edfb0cc6a3c1739a14c0bf0bea1536a`
  (uncompressed `four_fifth_column_branches.json`).

## Proposed theorem

For every positive ordinary seed n, if the actual canonical column projection
at time t is either [11,0,11,11,0] or [11,0,11,11,11], then t <= 8.
The existing `projectK 5` retains the full source width when it is smaller
than five. No values outside the canonical width are used.

A hypothetical palindrome at actual196 time t+1 cannot have either preceding
projection: t <= 8 places the next time inside the existing accepted finite100
no-palindrome theorem.

Combined with the overflowing-palindrome criterion and the actual late-width
bound, this eliminates the remaining fourth-column branch [11,0,11,11].
The combined consumer belongs to the parent. No conclusion about the other
remaining branches, nonoverflow palindromes, or the full196 conjecture is made.

## Why the short crossings matter

The two saved complete long closures contain78 and46 rows. Their union has122
distinct width-five rows. A proof that checked only these long rows would not
satisfy the actual PrefixR theorem: there are symmetric target rows that can
be entered from a shorter complete word.

Only the549 admissible full words of widths1 through4 were enumerated. Their
exact next full words require six added short rows and these six incoming edges:

| Exact short source | Exact next full word | Source rank | Target rank |
|---|---|---:|---:|
| [1,0,0,1] | [2,0,0,2] |0|1|
| [2,0,0,2] | [4,0,0,4] |1|2|
| [4,0,0,4] | [8,0,0,8] |2|3|
| [8,0,0,8] | [16,0,0,16] |3|4|
| [16,0,0,16] | [7,7,0,7,7] |4|5|
| [16,9,9,16] | [7,7,0,7,7] |0|5|

The completed tree has128 rows and maximum rank8. Both target ranks remain8.
The second last-row source [16,9,9,16] is kept independently; it is not folded
into the [16,0,0,16] case.

The Lean theorem `certificate_checked` independently evaluates the complete
existing `longPred 5` at every ranked row and
`(shortWordsK 5).all (shortDescentOK tree)`. It does not trust the saved
long edge lists or Python short enumeration. Existing
`shortDescentOK_sound` and `actual_iterPairs_rank_R` supply the actual
short/long ancestry argument.

## Ordinary-time bridge and sharpness

The numeric endpoint obtains canonical digits of the positive initial integer,
uses the existing `iterPairs_representation`, and identifies the target
canonical digits by canonical uniqueness. The projection is transferred using
`projectK_congr`; no arbitrary carry choices or saved state are assumed.

The additional exact sharpness control is
`orbit 1000 8 = 605605`, whose canonical six-column word begins
[11,0,11,11,0]. Thus the all-positive-seed bound8 is attained. This source
already visits earlier palindromes; no first-palindrome assertion is made.

The actual short chain behind that control is
[1,0,0,1] through [16,0,0,16] into [7,7,0,7,7], followed by three exact
ordinary steps to the target. It demonstrates why silently discarding short
crossings would lose actual trajectories.

## Public endpoints

- `certificate_checked`
- `iterated_prefix_ancestry`
- `ordinary_prefix_ancestry`
- `no_196_palindrome_after_prefix`
- `bound_is_sharp`

The first endpoint checks the untrusted finite data. The middle endpoints
reuse the existing semantic pipeline. The final endpoint is a small closed
ordinary control.

## Portable reproduction

With the saved long data in the checkpoint directory:

```sh
python research/checkpoints/direct196-overflow-e764/complete_prefix1011_short.py --saved-long-data research/checkpoints/direct196-overflow-e764/four_fifth_column_branches.json.gz
```

Both plain JSON and gzip input are supported. Output defaults to
`prefix1011_fifth_certificate.json` beside the script.
The script loads the122 saved long rows unchanged, enumerates only the549
short source words, closes their incoming edges, and reranks that finite graph.
It does not invoke the long inverse.
