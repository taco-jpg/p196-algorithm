# SAME-word compatibility for phase73 third coefficients11..16

## Result and exact hypotheses

The source Terminal73MiddleThird imports the existing incoming whole-word actual
relation, outgoing whole-word actual relation, and three-cell inlet theorems.
Every actual endpoint keeps the SAME width, rows, capsB proof, and base in
{0,80,160}. All four actual endpoints assume width >= 5.

Writing z = Q73[2] and y = Q73[3], the new source proves:
- For11 <= z <=16: Q72[3]+8=z or Q72[3]=z+1, and z-9 <= y <= z+2.
- For z=14:5 <= y <=9; y=9 forces actual highCarryAt Q73 scalarCarry73 4=0.
- For z=15:y=12 or13 or17; y=12 forces that SAME actual depth4 high carry=1.

Thus the actual fourth-coefficient domains are:
third11:2..13; third12:3..14; third13:4..15;
third14:5..9; third15:{12,13,17}; third16:7..18.
These are necessary domains. No surviving alternative is asserted to be
realizable by a complete caps cycle.

## Incoming two-column identity

The existing incoming Run fixes the correlated phase72 third coefficient and
low carry after it to (8,0) or(17,1). For b=Q72[3] and its actual next high bit k,
the moving-edge third coefficient satisfies
z=(b+l)%10+(p+(b+k)/10)%10.
At11<=z<=16 this forces b+8=z or b=z+1.

The next moving output is y=d+(b+k)%10, where d is the low-normalized digit of
Q72[4], hence0<=d<=9. The identical b,k occur in both equations. Elementary
integer arithmetic gives z<=y+9 and y<=z+2. The source derives every equation
from consecutive columns2,3,4 of the same canonical incoming trace.

## Outgoing obstruction for third15

The existing actual inlet theorem supplies H73(3)=1. The outgoing Run gives
Q74[2]=12, Q75[2]=9, H75(3)=1, and both low cuts at index3 equal1.
Let h=H73(4), k=H74(4), v=H75(4). These are actual cuts of the three rows.

With y=Q73[3], the next two coefficients are
d=(y+1)%10+(y+h)%10,
e=(d+1)%10+(12+(d+k)/10)%10,
and actual carry conservation requires (y+h)/10=1 and(e+v)/10=1.
All h,k,v are binary. The incoming bound gives y<=17. The new arithmetic
theorem proves y in{12,13,17}, with y12 requiring h1. Its proof is omega over
these exact equations; no finite graph, prefix trajectory, or model is used.

For third14, the existing actual depth3 inlet is0. The high-carry recurrence
then gives y<=9 and y9 forces its next high cut0. Intersecting the incoming
lower bound gives5<=y.

## Nonduplication and provenance

The retained15-triple cover permits every third11..18 when the second
coefficient is12. The already-authored IncomingPair restriction removes
second17, not these middle thirds. Existing three-cell inlet theorems fix
only the special depth3 bits for third14/15; they do not state the new
fourth-coefficient domains or the exact Q72 predecessor alternatives.

The separate current3759 source for third17/18 is unchanged. Semantic owns
its complementary outgoing consequences. The source equations and exact
callee bodies used here are retained in the complete API. Native and imported
raw-install qualifications remain unchanged.

## Execution boundary

This packet contains source authorship, exact immutable source retrieval,
declaration extraction, and1,052 static identity/API checks only.
No Lean/native call, physical predicate, graph replay, finite enumeration,
or synchronized product invocation occurred. The earlier synchronized query
is INVOKED_OUTCOME_UNAVAILABLE and was not replayed.
