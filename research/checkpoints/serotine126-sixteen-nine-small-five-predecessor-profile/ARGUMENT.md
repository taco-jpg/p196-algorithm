# SixteenNineSmallFivePredecessorProfile

The candidate states a necessary history for the SAME original196 canonical row with prefix [16,9,u], u≤7. Its callers are k≥5 和 W≥4. It derives W≥7 和 retains five exact predecessor witnesses, their admissibility, forward clocks, widths, full column joins, prefixes, low cuts 和 reflected cuts.

| Time | Width | Prefix | Forward clock | Low cuts | Reflected cuts |
|---|---|---|---|---|---|
| k−1 | W | [8,4,10+u/2] | NG | 0001 | 001(u%2) |
| k−2 | W | [4,2,5+u/4] | NG | 0000 | 000((u/2)%2) |
| k−3 | W | [2,1,2+u/4] | NG | 0000 | 000(1−u/4) |
| k−4 | W | [1,0,11] | NG | 0001 | 001(u/4) |
| k−5 | W−1 | [10,9,1] | G | 0110 | 100h |

Here h is the last actual reflected carry, bounded by1. Division is natural-number division. Every row has eight retained fields; the endpoint has40 such fields.

## Exact local equations

A nongrowing cell with low=high=0 has x<10 from its reflected quotient, hence x=y/2, next low=0 和 next high=y%2. For low0/high1, the x9 wrap emits9. The caller u≤7 therefore removes that corner by its actual output, giving x=10+u/2, next low1 和 next high=u%2. The subsequent nongrowing third cells give 5+u/4, 2+u/4 和11. Their reflected cuts remain (u/2)%2, 1−u/4 和 u/4 respectively.

Growth into [8,4,…] or [4,2,…] has delayed second at least7 or3, contradicting4 or2. Growth into [2,1,2+t], t≤1, forces old head11, old second9, low2=1 和 reflected high2=0. Its delayed third9 contradicts2+t. The exact copied OuterOne helper excludes a nongrowing input for head1. The final growing step then forces head10, second9 和 third1. No arbitrary carry bit is substituted for an actual correlated cut.

## Actual history 和 widths

The existing canonical predecessor adapter is copied literally. Its five calls occur at k through k−4; k≥5 supplies every positive-time premise. The first four steps are nongrowing, so their widths are W. The final growing width is W−1. Every call retains equality of all emitted columns with the SAME succeeding canonical row.

Current width4 would identify second9 with third u≤7, so W≥5 follows before the first adapter call. The final predecessor cannot have width4, because reflection would identify9 with1. It cannot have width5, because its central folded sum1 is odd. This proves W−1≥6 和 W≥7. No extra width caller, minimal-width assertion or occurrence claim is introduced.

## Reuse 和 scope

Twelve complete private declaration bodies are copied exactly from the authenticated ThreeFour, ElevenOne, G14 和 OuterOne source lineage. Their origins 和 full bytes are retained. Eight scalar proofs 和 five local profiles are new source. The copied explicit-carry growing bound is the corrected form. The failed old OneNine scalar is not used.

The intermediate [1,0,11] is compatible with the accepted Global inequalities. The source imports Foundation alone 和 does not claim a Global contradiction. Incoming owns the separate next incoming theorem for [10,9,1]; no composition is assumed. The existing FiveNineNine NG alternative remains unchanged.

The author executed9 text/API checks. No new or repeated scalar census, Lean compilation, official replay, original endpoint, binary acquisition or ref action occurred. The pair remains SOURCE_ONLY_NATIVE_PENDING until genuine review 和 native verification.
