# Joint original25/26 third profile

Status: source complete; independent source review PASS7f2536ac6647663f06675a3124785f6e60977138. Native verification pending.

Let q,x,y be the actual third coefficients at phases25,26,27. Let c be the actual high carry at phase25 depth3. The reviewed second-coefficient core supplies actual seconds12,5,13,7 at25..28.

The SAME stationary27 depth3 edge to actual28second7 gives (y+H27(3))/10=0, hence y≤9. At actual26, the output equation is

y=x%10+5+(x+H26(3))/10.

The last quotient is0 or1. Its zero branch forces x≤4. In its one branch x=9 would make y≥15; the remaining branch gives10≤x≤13. Thus x lies in0..4 or10..13.

The SAME stationary25 second-coordinate equation forces(q+c)/10=1. Its third-coordinate equation is

x=(q+1)%10+(q+c)%10.

The q=9 wrap is retained exactly: c=1,x=0. For q≥10, both remainders normalize to x+19=2q+c. Combining c≤1 with the two x intervals gives precisely the six profile clauses in the public theorem. In particular q12 和 q13 produce x outside both admissible intervals.

The adapter consumes only the actual original rows. Each physical edge is projected separately at depth3, with its own high carry. Original WidthSix supplies the required width. No carry from another row/depth, periodic unknown row identification or clock mismatch occurs.

Significance: this constrains the backward histories of the remaining third31 branches, especially their possible actual25 thirds10/14 or11/15. It excludes two original25 coefficient values without claiming any remaining branch impossible. Original Construction 和 ordinary196 remain unresolved.

Dependencies: accepted PrefixWindowCaps,ExceptionalHead,WidthSix,JointPhysical; pending source-reviewed Terminal25SecondTwelve c04b, final packetbb19/review8c1deb. Six exact copied private declarations come from source8e01 and are source reuse only; that module is not imported. Complete source, helper identities, registry preview 和 report are retained.

## Conditional four-case refinement

A third endpoint explicitly takes actual28third13 or18 as an extra premise. Let y=actual27third 和 d=H27(3). The same27 inverse gives(y+d)/10=0 和 R=(y+1)%10+(y+d)%10. The y9 wrap would emit9, contradicting the extra premise. Thus R=2y+1+d: R13 forces y6,d0, while R18 forces y8,d1.

The same26 third equation x%10+5+(x+H26(3))/10=y then gives x1 or10 when y6, 和 x3 or12 when y8. Combining these choices with the six-case theorem 和 the actual H25(3)≤1 bound gives the four exact correlated histories stated in the report. The actual25 depth3 edge supplies this last carry bound; no unbounded algebraic substitute is used.

This extension adds two scalar lemmas 和 one public adapter to source790e, preserving every original declaration, import 和 option byte. The first two endpoints remain unconditional. The third endpoint's13/18 premise remains explicit until a separate verified public theorem supplies it.
