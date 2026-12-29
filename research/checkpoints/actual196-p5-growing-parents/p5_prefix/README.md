# First-three-prefix exclusions without tail assumptions

**Every positive-seed decimal reverse-and-add orbit excludes [14,9,5] at
ages at least4 and [5,4,15] at ages at least5.** These statements retain the
caller's canonical digit function and width. No fourth or fifth column is
restricted. Both new modules compiled, passed official same-object replay,
passed five expanded imported type/axiom audits, and received independent
source review acceptance.

## Stronger raw implications

`FirstThreePrefixPredecessors.raw_fourteen_nine_five_inverse` proves that
any admissible complete source whose output begins [14,9,5] is nongrowing,
begins [7,4,12], and has low carries001/reflected carries011 through index3.
Growth is impossible because an overflowing outer coefficient cannot be14.

`FirstThreePrefixPredecessors.raw_growing_five_four_fifteen_inverse` proves
that any admissible complete source whose growing output begins [5,4,15]
begins [14,9,5], with low carries110 and first-two reflected carries00.
The third reflected carry is not fixed by this conclusion. Actual growth
remains a premise of this raw theorem. Both statements derive sufficient
width from the accepted actual-symmetry theorem, rather than adding a
five-column width assumption.

These are stronger first-three implications. The previously verified full
five-column classifiers remain unchanged and were not rerun.

## Numeric composition

All namespaces below begin `P196.Direct196Nongrowth`.
`FirstThreePrefixExclusion` exports:

- `numeric_after_four_no_fourteen_nine_five n t hn ht q L hq`, requiring
  `0<n`, `4<=t`, and the supplied `Canonical (orbit n t) q L`.
- `numeric_after_five_no_five_four_fifteen n t hn ht p L hp`, requiring
  `0<n`, `5<=t`, and the supplied `Canonical (orbit n t) p L`.
- `decimal196_after_five_no_five_four_fifteen t ht p L hp`, the literal196
  after5 specialization with the same supplied canonical row.

The Q theorem reuses the accepted R7412 age-at-least3 exclusion. The P
theorem obtains incoming growth from the accepted436 theorem, then applies
the new raw P implication and Q exclusion. The explicit age bounds justify
every predecessor time. The target prefix's width requirement `3<=L` is
retained and expanded explicitly in `Audit.lean`.

The five full audited argument counts are4/5/7/7/5. Each endpoint depends
only on `propext`, `Classical.choice`, and `Quot.sound`. No native decision,
custom axiom, admission, inverse enumeration, or rank propagation is used.

## Actual verification history

| Stage | Exit | Seconds |
| --- | ---: | ---: |
| Raw revision1 | 1 | 3.090103 |
| Raw revision2, interrupted | -9 | 5.581445 |
| Same raw revision2, one worker | 0 | 3.706747 |
| Numeric module, first attempt | 0 | 6.834795 |
| Initial checker, interrupted | -9 | 5.326401 |
| Same-object checker, one worker | 0 | 8.015082 |
| Full expanded imported audit | 0 | 1.802239 |

The first raw failure was one unclosed omega goal. Revision2 replaces that
step with the accepted column equation and decimal output bound, leaving
the public statements unchanged. Failed logs and both source revisions
are preserved. No object was produced by the failed raw attempts.

The two SIGKILL origins are undetermined. Identical-source compilation
passed with `-j1`; identical-object replay passed with
`LEAN_NUM_THREADS=1`. Both final objects remained unchanged throughout
checker attempts and audit. The successful checker replayed exactly the
two new modules. Every stage retained the 8GiB and1200-second limits.

`verification.json` binds source/object identities, all real receipts,
accepted provider identities, lexical scans, and independent review.
`PROVIDERS.json` describes the inherited objects and sources: provider
compilations0, provider replays0. Their working-directory paths are symlinks
and are recorded separately in `MANIFEST.json`.

The two new objects have `.olean.xz.base64` transport copies. Decode Base64,
then XZ; `object_transport.json` records both original and encoded identities.
Round trips were checked without native execution. Root handles publication.
The all-age literal196 composition belongs to the separate all-time module;
the original palindrome-avoidance conjecture remains unresolved here.
