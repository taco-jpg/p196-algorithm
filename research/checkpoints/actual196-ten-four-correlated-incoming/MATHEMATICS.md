# Complete correlated ten-four incoming history

Status: SOURCE_ONLY_UNCOMPILED. Two full actual-orbit endpoints, with complete expanded imported callers. The current author checks are not genuine review or Lean compilation.

## Generic actual statement

Given the supplied Canonical orbit196 row d at clock k 和 width W>=5 with exterior[10,4,5+9b,9+9b], b<=1, the source proves W>=6 和 positive k. It obtains the SAME canonical predecessor p at clock k-1, length L>=5, with its whole Admissible array, exact nextWidth=W, 和 the pointwise join at every i<W. The two possibilities are:

| Incoming branch | Width | Source exterior | Low carries0..4 | Reflected carriesL..L-4 | Guards |
|---|---|---|---|---|---|
| Nongrowing | L=W | [5,2,2+5b,9+5s] | [0,0,0,0,s] | [0,0,0,1-b,1-b] | s<=1, b+s<=1 |
| Growing | L=W-1 | [9,14,9,18] | [0,0,1,1,1] | [1,1,1,1,t] | b=0, t<=1 |

Both possibilities concern the SAME predecessor returned by the actual transition. No source profile is asserted to occur in orbit196 merely because it satisfies local equations.

## Width boundary

At W=5, admissible reflection equates target columns1 和3. These are4 和9+9b, a contradiction. Hence W>=6. In the nongrowing case L=W; in the growing case the actual nextWidth gives L+1=W. Both give L>=5 before either actual predecessor cut is applied. No minimum-width premise is silently assumed.

## Nongrowing branch 和 wrap

The first three paired cells force source5,2,2+5b; low carry3 is0 和 reflected carryL-3 is1-b. The exact fourth NgCell then gives source9+5s, reflected final carry1-b, 和 b+s<=1.

| b | s | Fourth source | Final reflected carry |
|---|---|---|---|
| 0 | 0 | 9 | 1 |
| 0 | 1 | 14 | 1 |
| 1 | 0 | 9 | 0 |

The two b0 wraps are both retained. The scalar census is limited to this exact bounded fourth equation 和 the two new growing equations; it is not a graph search.

## Growing branch

Head10 forces source9, low carry1=0 和 reflected carryL-1=1. Second4 forces source14 和 low carry2=1. Let a,c,t be the actual reflected carries at L-2,L-3,L-4. The third quotient/emission gives source third9(a+b), b<=a, 和 low carry3=a.

If a=0, then b=0 和 the SAME actual predecessor begins[9,14,0]. The Task24 actual cut excludes it at its verified length L>=5. Thus a=1.

Using the actual third reflected quotient, the fourth quotient 和 fourth emission now force source fourth18 和 c=1. If b=1, the SAME actual predecessor begins[9,14,18,18], contradicting Task24's actual fourth<=17. Therefore b=0, leaving [9,14,9,18] with the displayed complete carry ports. The remaining reflected t bit is retained.

## Full existing history retained

The second endpoint consumes the complete reviewed Task23 parent once. Its2387-byte raw type is recovered by removing exactly the1733-byte appended conditional. Every earlier p/q witness, canonical clock, width, map, carry vector, scalar quotient, emission, 和 bit guard is returned literally.

Only u=1 is extended. The old guards give a=0 和 b=c on the SAME q at ((k-1)-1), width W-1. Its exterior becomes[10,4,5+9b,9+9b], so the generic theorem applies. The newly retained r is at (((k-1)-1)-1). Its length J equals W-1 in nongrowth or (W-1)-1 in growth, 和 its pointwise join is to that same q. The u0 branch remains unchanged. Fresh binders sR,tR avoid confusing the new source's carries with the earlier q carry t.

## Dependencies 和 limits

Eleven utility bodies are literal reuse, without new credit. Foundation 和 PrefixObstruction are accepted interfaces. Task24's two actual cuts are source-only; author62/0 is not an independent review or native acceptance. Root's complete Task23 genuine report59/0 is retained separately 和 remains native-pending. Its Task22 ancestor is not independently upgraded here.

This is a complete conditional third-step frontier from an actual[2,11,9,1+7u] row. It is not yet a complete reduction from the original B profile: the corrected NG-F route to these return ports remains an outstanding full-history proof. No further relaxed graph expansion is justified by this checkpoint. P196 remains undecided.
