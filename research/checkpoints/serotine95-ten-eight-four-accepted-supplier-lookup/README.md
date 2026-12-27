# Accepted suppliers for the proposed [10,8,4] pruning route

This is a bounded documentary lookup, not a new Lean proof or a new acceptance claim.

## Result

The three authorized queries in the unchanged accepted 4194-key tree return none:

| Prefix | wordCode | lookupC | Actual-row guard |
| --- | ---: | --- | --- |
| [10,8,4] | 10625 | none | 100 <= t |
| [5,4,2] | 8742 | none | 100 <= t |
| [2,12,0] | 7809 | none | 100 <= t |

`Direct196Overflow.ForwardPrefix.late_prefix_mem` takes exactly t, L, d, a canonical actual-row proof, and 100 <= t. It returns 3 <= L and membership of the same row's three-column word. If the first queried row is at k-1, direct use requires 101 <= k.

The generic accepted `FiveSmallIncoming.five_small_incoming_cover` has six explicit arguments and retains both modes. Its positive-clock actual constructor `FiveSmallActualIncoming.actual196_five_small_incoming` has seven arguments and preserves the target, one SAME predecessor, its width, and all successor-column joins. For emitted second column 4, its cover retains NG [2,12,...] with low 001/reflected 010 and G [14,9,...] with low 011/reflected 100. It contains no third-column contradiction.

The existing `Actual196OuterOneGlobal.actual196_outer_one_tail` has no clock or width premise and excludes a supplied SAME actual [1,6,0] row. This packet proves none of the proposed earlier edges. Early-time all-times pruning remains unestablished here. The all-times `A124W3Final.no_196_outside_fset` theorem concerns palindrome-leading words, not arbitrary actual pair-sum prefixes.

## Complete evidence and reproduction

- INPUTS.json contains all 14 full relevant source/audit texts, all four full saved acceptance bodies, two complete original forward-module accepted rows, exact provenance, and both issue comments.
- HANDOFF.json contains the seven full public types and all exact clock premises.
- POINT_LOOKUPS.json contains only the three queried paths.
- point_lookup.js follows published lookupC branches. It does not enumerate the set, construct a closure, or execute a scalar census.
- LOOKUP_CHECKS.json records 65 current documentary checks and zero failures.
- Run `node reproduce.mjs` to reproduce the same three lookups and documentary checks from the complete saved input. This is a JavaScript text/data check; it does not invoke Lean or any native verification.

The initial point paths were measured before an exec-store reset. They are preserved explicitly; one post-reset packet reproduction matches them exactly. No historical native checks are re-executed or counted as new proof credit.

The FiveSmall acceptance records are target-only historical acceptances and explicitly retain blocked separate canonical integration. No new object readiness is implied.

Only this research prefix is added. The active FIVE gate and the three-predecessor source are unchanged. P196 remains UNDECIDED.
