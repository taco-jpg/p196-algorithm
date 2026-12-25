# Paired fourth-coordinate histories

Status: source-reviewed; uncompiled; unreplayed.

The premise is the actual original36 prefix `[13,17,3,1,15]` under the unchanged original cap predicate, for the same independent offset `b ∈ {0,80,160}`. The exact earlier-history dependency supplies the actual34 prefix `[1,A,4,D]`, with `(A,D)=(7,6),(7,15),(16,15)`. The exact middle-history dependency supplies two paired actual31/32/33 first-three prefixes. All depth4 inlets below come from new physical depth4 projections; the middle theorem's depth3 inlets are never substituted for them.

## Stationary33 inversion

For source `[10,3,2,w]`, the actual third-coordinate equation is `2+(2+(w+c)/10)%10=4`. The bounded quotient is split into 0/1, forcing 0. The second coordinate fixes A=7; the fourth equation reduces to 2w+c=D. Thus (D,w,c) is (6,3,0) or (15,7,1).

For source `[10,7,12,w]`, the same-coordinate equations force A=16, D=15, quotient0. The coefficient9/carry0 wrap would emit9, so it cannot emit15. The remaining fourth equation gives w=7,c=0.

## Moving32 inversion

The physical depth4 projection has source length4, target length3. With source `[18,1,2,r]` 和 target `[10,3,2]`, the last equation is `r%10+(2+(r+c)/10)%10=2`; its two actual quotient bits force r=0. With source `[18,1,6,r]` 和 target `[10,7,12]`, the corresponding equation forces r=6 or15. No assertion fixes the actual H32(4).

## Stationary31 inversion

The first middle-history branch now has target32 `[18,1,2,0]`. Its actual third equation forces (w+c)/10=1. The fourth equation `(w+1)%10+(w+c)%10=0` retains exactly w=9,c=1.

The second branch has target32 `[18,1,6,T]`, T=6 or15. Again the actual quotient is1. The w=9,c=1 wrap emits0, so the nonwrap equation gives (T,w,c)=(6,12,1) or(15,17,0).

## Final correlated rows

| SAME31.take4 | H31(4) | SAME32.take4 | SAME33.take4 | H33(4) |
|---|---:|---|---|---:|
| [8,10,10,9] | 1 | [18,1,2,0] | [10,3,2,3] | 0 |
| [8,10,10,9] | 1 | [18,1,2,0] | [10,3,2,7] | 1 |
| [8,10,12,12] | 1 | [18,1,6,6] | [10,7,12,7] | 0 |
| [8,10,12,17] | 0 | [18,1,6,15] | [10,7,12,7] | 0 |

The complete source expresses the first two rows as one outer branch with an inner disjunction. All entries refer to the same original row sequence. The existing cap width result permits the depth4 projections; the public endpoint adds no width premise. This theorem refines necessary histories; it makes no full-family exclusion or acceptance claim.
