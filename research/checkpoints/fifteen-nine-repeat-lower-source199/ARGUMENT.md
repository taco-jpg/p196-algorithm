# Candidate same-row U15/Q9 repeat to lower/U8

Status: source-only, awaiting independent review 和 actual native gates.

At the selected initial column m, the base9 continuation with U(m)=15 和 Q(m)=9 forces matched base6, T(m)=11, R(m)=4, low U/T/R carries011, 和 reflected-after carries110. The conclusion is conditional on the actual next Q value also being9; the original26 caller assumptions are unchanged.

At the next column j=m+1, the carried low bits are110. Write a,b,c for the actual reflected-after U,T,R bits. The incoming high equations give (u+a)/10=1, (t+b)/10=1, (r+c)/10=0. With Q(j)=9, the ordinary no-growth emissions reduce to t+20=2u+1+a, r+20=2t+1+b, 和2r+c=9. The bit bounds force r=4,c=1,t=11,b=1,u=15,a=0. The original matched-ancestor phase equation then forces the same P row into matched base9. No reflected P bit is fixed.

At j+1, the reflected incoming U/T/R bits are011. The first equation gives U≤9. A normal matched transition from base9 would force U=9; its actual row equations force T=9 和 R=0, contradicting the reflected incoming R carry1. The upper transition would emit19, also excluded. Thus the same phase must be LowerMismatch with U=8. The needed width room follows from P0=10 和 reflection, as in the existing accepted ancestor API.

The accepted same_lower_head_ten_finite_matched_return is then called once on this actual lower state. Its selected finite first matched return, matched base≤8, emission base+10, 和 entire intervening lower/U9 interval remain intact. No new spatial descent is reproved.

The full26 wrapper retains the entire prior conclusion 和 selected finish/base/run. It derives the Q14 starting value from the existing parent branch, then applies the accepted FourteenTwoNinesFutureReturn to the actual Q14,9,9 segment. That preserves the actual FutureBoundary at j, the reflected-Q-bit equality 和 B(j) coefficient formula. These facts do not yet close the future evolution of the subsequent lower/U8 branch, other U15/U16 branches, or the global P196 conjecture.
