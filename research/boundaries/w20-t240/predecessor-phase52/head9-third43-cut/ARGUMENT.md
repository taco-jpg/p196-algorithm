# Argument and continuation

Status: source-reviewed argument with complete uncompiled Lean candidate. REPORT.md and REVIEW.json give the exact qualification.

Let Q43=[11,12,10,2,Y,...]. Original42 starts [4,A,B,D,E,...] with actual suffix carry c42 at index5. Accepted partial-edge equations give A=8 or17, B=2 or11. Output fourth2 forces D=0, or D=9 with (E+c42)/10=1. Its output fifth is
\[
Y=(E+(D+(B+A/10)/10)/10)\bmod10
 +(D+(E+c42)/10)\bmod10.
\]
The low summand is at most9. The high summand is at most1 for D=0 and0 for D=9. Hence Y<=10: phase42_ten_two_fifth_bound.

For the SAME row43, let c43 be its actual carry at index5 and q=(Y+c43)/10. Actual44 starts
\[
[3,6,1,5+q,E'],\qquad E'=Y\bmod10+(Y+c43)\bmod10.
\]
Moving44 uses its own actual suffix carry c44. Output45 third7 forces q=1 and source44 fourth6. Output45 fourth12 forces E'=6 or15. With Y<=18 and c43<=1, this gives Y>=13: phase43_c_fifth_lower.

The wrapper obtains width>=5, coefficients<=18 and each physical suffix carry directly from capsB. It uses5-to5 crops at42/43 and5-to4 at44, for all three independent offsets. The bounds conflict.

The public actual-cap endpoint is caps_phase45_c_excludes_phase43_ten_two. The registry is a preview and the source stays excluded until gated. Actual compilation, official replay and axiom audit remain required.

A separate minimal consumer combines this cut with Terminal48B14EarlierProfile and the actual45 HeadProfile to reduce its six cases to five. Do not repeat that arithmetic or treat this local cut as a P196 resolution.
