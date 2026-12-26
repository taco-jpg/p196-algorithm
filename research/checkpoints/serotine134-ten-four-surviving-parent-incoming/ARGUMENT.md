# SAME-row ten-four incoming profiles

Status: SOURCE_ONLY_NATIVE_PENDING. The paired source 0bc95f9bbebfb33d6f2b9176fa3d81299b44446c imports only the accepted Foundation. It supplies a necessary predecessor profile; it does not assert that any listed word occurs or is realizable.

## Exact caller and witness

The caller supplies Canonical (orbit 196 k) d W, positive k, W at least 5, bits v,w with w at most v, and the literal folded prefix [10,4,6+9*v,9*w] of that same d/W row. The conclusion retains a canonical predecessor a at k-1, its actual width L, admissibility, nextWidth = W, and every column equality below W. Thus the coefficient and carry alternatives all belong to that one supplied predecessor.

For the retained R82 source35 witness, instantiate k=t-17 and the caller width as W-1. Its original t at least 110 and already derived W at least 27 imply the new caller guards. The existing current-row cuts [0,1,0,v,w] and [1,0,v,w,H] remain external correlations on the original a. This theorem does not replace those facts or infer a new branch selector.

## Coordinate convention

For the predecessor folded function p, low[i] means carry p i and high[i] means carry p (L-i), for i=0..4. The target coefficients are nextColumns p L at literal indices0..3. All equalities refer to actual carries; no independent replacement carry variables appear in the public conclusion.

| Target prefix | Incoming clock | Predecessor prefix | Low0..4 | High0..4 |
|---|---|---|---|---|
| [10,4,6,0] | nongrowth, L=W | [5,2,3,0] | [0,0,0,0,0] | [0,0,0,0,0] |
| [10,4,6,0] | growth, L+1=W | [9,14,10,9] | [0,0,1,1,1] | [1,1,1,0,0] |
| [10,4,15,0] | nongrowth, L=W | [5,2,7,10] | [0,0,0,0,1] | [0,0,0,1,0] |
| [10,4,15,9] | nongrowth, L=W | [5,2,7,9] | [0,0,0,0,0] | [0,0,0,1,1] |
| [10,4,15,9] | nongrowth, L=W | [5,2,7,14] | [0,0,0,0,1] | [0,0,0,1,1] |

The last two alternatives use the actual low4 bit b in the source: p3=9+5*b, b at most1. This retains its exact relation to the outgoing carry.

## Nongrowing calculation

The accepted no-overflow equation, both carry transitions and the bounds are packaged by NgCell. At the outer coefficient, output10 forces p0=5 with low1=high1=0. Output4 then forces p1=2 and low2=high2=0.

If v=0, the supplied w≤v gives w=0. Output6 gives p2=3, low3=high3=0; output0 gives p3=0 and both fourth cuts0.

If v=1, output15 gives p2=7, low3=0, high3=1. Output0 forces p3=10, low4=1, high4=0. Output9 forces high4=1 and p3=9+5*low4. These are exact consequences of the original scalar equations, proved with ordinary omega.

## Growing calculation

Output10 at the edge forces p0=9, low1=0, high1=1. The next delayed emission equals p1 modulo10, so output4 and the reflected quotient force p1=14. Therefore low2=1.

The third emission is (p2+1)%10 + (14+high2)%10. Its scalar proof splits the actual high2/high3 bits into their binary cases. The target 6+9*v forces v=0 and either p2=1,high2=0 or p2=10,high2=1. Since w≤v, the fourth output is0. In the first branch its reflected contribution (1+high3)%10 is positive, a contradiction. In the second branch low3=1; zero fourth output and the reflected transition force p3=9, high3=high4=0 and low4=1.

The source consequently preserves the growing branch only for [10,4,6,0]. It does not discard it by an unproved occurrence argument.

## Reuse and limits

The canonical predecessor construction reuses the exact existing representation_next, canonical decimal-length uniqueness and value_injective transport pattern. Nine private helper bodies are source-identical to the reviewed b8 packet. growing_head uses the exact direct positivity projection from a19a, avoiding its historical failed omega call. Those source identities do not assert acceptance of the b8/a19a module; the only imported dependency is Foundation.

The earlier R82 incoming_one_five_ten_six producer is not reproved. The separately owned generic five-two/two-eleven clock results are not reproduced. The deeper6-tail continuation belongs to incoming_repair_gate; this source owns only the first edge for all three target words. Further15-tail work, if useful, remains separate.

No native process, original endpoint, accepted-proof replay, search, numerical census, branch update or native gate mutation occurred.
