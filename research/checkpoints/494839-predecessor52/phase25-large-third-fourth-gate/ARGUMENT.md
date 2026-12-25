# Original25 large-third fourth gate

Status: complete source; independent source review, compilation, official replay 和 endpoint audit pending.

## Exact statement

Under original `capsB width rows=true` 和 any independent offset b=0,80,160, let R be actual25 third coefficient 和 T its fourth coefficient. If10<=R<=17, then T<=R+1; if T=R+1, actual highCarry(b+25,Q25,4)=0. There is no additional width, tail or inlet premise. WidthSix supplies the required depths. ActualH26(3) remains unspecified.

## SAME24 local equations

The reviewed original24 profile gives source24 first three [14,3,z], with z=9 or18. The reviewed phase25 core gives source25 second12; accepted original heads are14 at24 和8 at25. Project the SAME actual24 depth5 edge with source [14,3,z,w,v], target [8,12,R,T], 和 c=actualH24(5). Put k=(v+c)/10 和 h=(w+k)/10; both are bounded by1.

The second, third 和 fourth output coordinates are:
- z%10+(3+(z+h)/10)%10=12.
- (w+z/10)%10+(z+h)%10=R.
- (v+(w+z/10)/10)%10+(w+k)%10=T.

For z=9, the first displayed equation forces h=0. Consequently w<10 和 the third output gives w+9=R. For z=18,h=0 gives the same relation, except w=9 would wrap to8;10<=R excludes that crossing. Thus both small branches have1<=w<=8. If z=18,h=1, w=9 would give9, also excluded; the remaining branch has10<=w<=17 和 w=R.

## Bounds 和 equality

In either small branch, the fourth equation reduces to T=v%10+w+k. Since v%10<=9 和 k<=1, T<=w+10=R+1. Equality forces v%10=9 和 k=1. The actual coefficient bound v<=18 then gives v=9; from k=(v+c)/10=1 和 c<=1 follows c=1.

In the large branch, the fourth equation is T=(v+1)%10+(w+k)%10. For k=0 it is at most w-1; for k=1 it is at most w. The value9 crossing in (v+1)%10 remains valid 和 is never discarded. Therefore this branch cannot attain R+1.

The source theorem records the equality witness w+9=R, w<=8, v=9, c=1, all from the SAME actual24 edge.

## Full actual-edge carry gate

At equality, actual source24 first five are [14,3,z,w,9]. The original closed incoming low port at24 is1. Its low carry at depth5 is:
- z=9: (9+w/10)/10=0.
- z=18: (9+(w+1)/10)/10=0.

Both follow from w<=8. These are computations on the full original row through its exact five-prefix, not chosen low ports. Source coefficient at index4 is9 和 actualH24(5)=1. The separate actual25 depth4 projection bounds actualH25(4)<=1.

Assume the target carry is1. Apply the already accepted `moving_nine_tail_dual_impossible` to the full original24 edge, source time b+24, target time b+25, source depth5 和 target depth4, with source9/L0/H1 和 targetH1. Its contradiction leaves actualH25(4)=0.

## Provenance 和 scope

Eight private helper declarations are byte-identical to the prior reviewed14 gate: seven retain the exact2f7b source attribution 和 `caps_edge` retains the accepted4e9 body. Three new scalar lemmas generalize the constant14 arithmetic; one public actual-caps adapter preserves all separate row/depth carries. The source imports the same seven modules as the prior14 result, without importing or modifying that result.

This necessary bound does not exclude an entire third-coefficient branch or assert a P196 resolution. Both reviewed24/core25 dependencies remain uncompiled/unreplayed. Frozen priority8 和 the light6 source-only plan are unchanged. No compiler, checker, solver, census, cache, ledger or ref action was performed.
