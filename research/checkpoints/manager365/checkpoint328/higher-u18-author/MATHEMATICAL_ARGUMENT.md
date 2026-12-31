# SAME u18 high sixth-column return restriction

Status: SOURCE_ONLY_UNCOMPILED. Source: 7cd640b228f51f7e6f23bd598061c3b07757b957.

## Exact existing boundary

The theorem keeps the original 13 parameters of eighteen_return_intersection.
Its complete old conclusion is the first conjunct. Only the added conclusion is
guarded by 13 <= q6. The original System supplies 8 < L, W = L+1 和 the same
growing/coupled context. Every sixth-column map is already supplied by the old
record; the only new bound uses P-7<=P, so no additional private room parameter
is needed. No new row, return index, clock, room or canonical premise is introduced.

Let Q=q6, H=h6, x=carry h(P-7), y=carry p(P-7), z=carry g(P-7).
These are actual carry function applications; x,y,z <= 1. Write T=nextColumns g P.
The retained HighInputQCell gives H+2=Q 和 both ordinaryQ7/reflectedQ6=1.
For 13 <= Q <= 18, 11 <= H <= 16; therefore the true H recurrences give
ordinaryH7=reflectedH6=1. The same maps give:

    P6 + 23 = 2 Q + x
    G5 = 2 + reflectedP6
    ordinaryP7 = (P6+1)/10
    reflectedP6 = (P6+y)/10
    G6 + 10(ordinaryP7+reflectedP6) = 2 P6 + 1 + y
    ordinaryG6 = 0
    ordinaryG7 = G6/10
    reflectedG6 = (G6+z)/10
    T6 + 10 ordinaryG7 = G6 + G5 + reflectedG6
    ordinaryT6 = 1

The complete original GuardedRColumn at6 is retained, including its actual
ordinary/reflected bounds, successor recurrences, LowGuard 和 alphabet.
Its LowGuard is the true exceptional-nine disjunction or
2*(T6%10)+ordinaryT6+reflectedT6 <= 9. No free successor inlet is substituted.

## Symbolic restrictions

| Q | P6 | G5 | G6 | Necessary guard/carry restriction |
|---|---|---|---|---|
| 13 | 3+x | 2 | 7+2x+y | Same return6 iff x=y=1. |
| 14 | 5 | 2 | 11 | x=y=0; T6=4. |
| 15 | 7+x | 2 | 15+2x+y | x+y>=1; T6=8+2x+y; same return6. |
| 16 | 9 or10 | 2 or3 | 9,0 or1 | Exactly the three correlated alternatives below; same return>=7. |
| 17 | 12 | 3 | 6 | x=y=1; T6=9; same return>=7. |
| 18 | 13+x | 3 | 7+2x+y | Same return6 iff x=y=1. |

For Q=14, the actual P cuts are0; ordinaryG7=reflectedG6=1.
Thus T6=4+2x+y lies in4..7. The exceptionalT6=9 alternative is impossible,
while the regular guard with ordinaryT6=1 forces T6<=4. Hence x=y=0.

For Q=15, both P cuts are0 和 both G cuts are1.
If x=y=0, the same map forces T6=8, contradicting either branch of LowGuard.
Therefore x+y>=1, which gives G6>=16. This excludes only the zero inner pair.

For Q=16, ordinaryP7=1. The true reflectedP6 threshold at P6=9 is retained.
The complete correlated alternatives are:

- x=0,y=0,P6=9,reflectedP6=0,G5=2,G6=9,T6=11+z.
- x=0,y=1,P6=9,reflectedP6=1,G5=3,G6=0,T6=3.
- x=1,y=0,P6=10,reflectedP6=1,G5=3,G6=1,T6=4.

The omitted x=y=1 would force T6=5 with ordinaryT6=1, violating LowGuard.
In the G6=9 alternative, z remains the actual reflectedG7 port; it is not fixed.

For Q=17, both P cuts are1, while ordinaryG7=reflectedG6=0.
The same map gives T6=6+2x+y in6..9. The regular guard is impossible; its
exceptional-nine branch forces x=y=1. Therefore P6=12,G6=6,T6=9.

For Q=13 和 Q=18, the exact equation G6=7+2x+y with x,y<=1 gives
10<=G6 iff x=y=1. The source does not claim that every retained assignment
extends to a full word or actual orbit.

## SAME supplied return

The existing parent returns k=2 和 retains the original FirstGReturn/complete
RetainedPostReturn at3+k 和 at5, for the very same returnIndex.
Its exact equivalence returnIndex=6 iff10<=G6 is reused directly:

- Q13/Q18: return6 iff the actual innerH7/innerP7 pair is1/1.
- Q14/Q15: the same supplied return is6.
- Q16/Q17: G6<=9, so the same supplied return is at least7.

The old not-return6 => return>=7 implication remains explicit for every high case.
No new return is chosen. All original terminal/center alternatives remain inside
the full RetainedPostReturn predicate.

## Limits

This is a same-record necessary restriction. The high coefficient cases are
not whole-word realizability claims, whole-u18 exclusions or an actual196
occurrence. All q6=10/11 outcomes remain in the whole old conclusion.
Delayed high-mode histories still require later actual map/guard information.
No numeric enumeration, native invocation, host access, provider replay or ref
action occurred. Every Lean source/audit remains uncompiled.

## Proof-local toolchain amendment

The original draft3b71d remains immutable. Two positive-proposition contradiction
sites now use the existing core `apply Classical.byContradiction` / `intro` form.
All headers, definition bodies 和 audit bytes remain unchanged. The external
6e41/c7d0 failure is actual historical evidence; exposure of this draft is
source-inspected, with no local compiler event. Broader ancestor compatibility
remains Root-owned 和 unexecuted.

The intermediate f1e5 draft is also preserved. A source inspection found its
private6<W parameter unnecessary for the actual P-7<=P bound. Four exact spans
remove that private parameter 和 its unused derivations; all public headers,
definition bodies 和 audits remain literal. This is a prospective strict-source
cleanup, not an observed compiler failure.
