# Original32 has second coefficient1

Status: complete source with independent source-only PASS. Compilation, official replay 和 endpoint audit remain pending.

## Exact endpoint

For original caps 和 independently b=0,80,160, the second coefficient of actual row b+32 is1. The theorem adds no width, predecessor, inward-carry or periodicity assumption. Accepted WidthSix supplies the depth2/3 projections used below.

## Fixed ports 和 shared rows

The fixed head/low-inlet data are:

| Phase | Head | Low inlet | Clock | Advance |
|---|---:|---:|---:|---:|
|28|9|1|1|1|
|29|17|0|0|0|
|30|15|1|1|0|
|31|8|1|0|0|
|32|18|0|1|1|
|33|10|1|0|0|

Only these known ports repeat. Every source row 和 inward high carry remains the actual one at b+s. The accepted partial-edge theorem projects28 depth3 to29 depth2,29/30/31 depth2 to depth2, 和32 depth2 to33 depth1.

## Upper bound from the original28 edge

Write actual28's first three coefficients as[9,a,z] 和 its actual depth3 high inlet as c. The moving target head17 implies the quotient (a+(z+c)/10)/10 is0: quotient1 would reduce the preceding high digit9 to0, leaving an output at most9. With quotient0, (a+1)%10=8 and a+(z+c)/10<10 force a7. The next output is z%10+7+(z+c)/10, hence actual29 second<=17.

## The second32=10 alternative

The moving32 head10 equation permits actual second32=1 or10. Suppose it is10.

The SAME31 stationary edge has source[8,a] 和 target[18,10]. The head equation forces the actual high quotient1. The a9/c1 wrap gives the second output9, so it is retained and excluded by the actual output10. For a>=10, the second equation is2a+c-20=10, hence a15.

The SAME30 clock1 stationary edge therefore has target second15. Its source second a satisfies (a+1)%10+(15+(a+c)/10)%10=15. Quotient0 is too small; quotient1 forces a18.

The SAME29 stationary edge therefore has target[15,18]. Its head fixes quotient1. The a9/c1 wrap gives0, so it is excluded by output18. The remaining equation2a+c-19=18 forces actual29 second18.

That contradicts the earlier upper bound on the SAME actual29 second coefficient. Thus the second32=1 alternative is necessary.

## Proof status

The source imports only accepted PrefixWindowCaps, HeadDomains, WidthSix 和 JointPhysical modules. The five arithmetic implications split already-bounded0/1 quotients; no new census, native query, solver or tail induction was run. Independent review checked all ten private declarations, the public adapter, the exact original Spec ports 和 imported API signatures. This record does not claim successful elaboration or canonical acceptance.
