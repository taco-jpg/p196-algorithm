# Complementary original16 Z9 eleventh domain

The endpoint keeps original caps, b in {0,80,160}, width at least11, the exact original16 ten-prefix [17,P,X,R,S,T,U,V,W,A], and the exact original17 ten-prefix [10,7,6,4,6,6,8,9,13,B]. Its original alternatives are B12/17 and either A18 or A9 with both actual H16(10)=0 and actual L16(10)=0. No additional coefficient or carry choice is introduced.

Append the genuine original16 coordinate10 C using width>=11. The same actual16 moving depth11 crop and original17 depth10 crop yield

    (C+(A+L9)/10)%10+(A+(C+H16(11))/10)%10=B.

The bounded prefix gives L9<=1. Actual crop bounds give C<=18 and H16(11)<=1.

For A18 the finite helper proves (18+L9)/10=1. The adapter explicitly unfolds lowCarry on the original ten-prefix and its original low inlet1, deriving actual L16(10)=1. The output formula is therefore (C+1)%10+(18+(C+H16(11))/10)%10=B. Its complete bounded cases give C3/12 at B12 and C8/17 at B17.

For A9 the original zero low carry unfolds to (A+L9)/10=0. The actual high-carry recurrence at the original index10 transports H16(10)=0 to (C+H16(11))/10=0, hence C+H16(11)<10. The same output reduces to C%10+9=B. The second finite helper yields C3 at B12 and C8 at B17. It includes every bounded C and both H16(11) choices; coefficient9 boundary cases are retained.

The returned disjunction keeps the B/A/C correlations. The A18 carry is derived, while the A9 zero carries remain exactly the original branch assumptions. The new 8e6 module's A4/13 helpers do not apply to this branch and are not duplicated.

The first qualified local Lean4.19 attempt passed in2.6139108579991444 seconds, unchanged source,6GiB/1200s/-j1. Both scalar lemmas have no axioms; the adapter uses only propext, Classical.choice and Quot.sound. Official acceptance and independent source review remain pending. No dependency or successful earlier target was recompiled.
