# Actual seventh-cell bounds for the surviving fifth-ten arms

Status: complete mathematical argument and Lean source; UNCOMPILED. P196 remains UNDECIDED.
Source: 5985b5c9eb7d1894439b97429b0a5ece0c2594b0. The imported Seventh SOURCE02 is independently reviewed but still awaits native acceptance. No runtime input map is asserted.

Let p=A(9,0), q=A(9,1), y=A(9,2) in the SAME actual SeventhTrace, whose anchor is j=1+w for w>=7. Let a=L(9,0), b=L(10,0), e=L(9,1), f=L(10,1), t=L(11,2). All inlet/outlet ports remain actual carry values in{0,1}.

## Fourteen arm

Assume q=14,e=0,f=1. The equation e=floor((p+a)/10) gives p<=9. The right-to-left carry beside p is floor((14+H(9,2))/10)=1. Hence p10=(p+a)%10+(p+1)%10. If p<=3 then p10<=8, so floor((p10+b)/10)=0, contradicting f=1. Therefore4<=p<=9.

If p=4 and a=0, then p10=9, and f=1 forces b=1. If a=1 the other disjunct already holds. Thus p=4 implies a=1 or b=1. If p=9 then e=0 forces a=0; p10=9 again forces b=1.

The public endpoint obtains e=0 from the accepted Sixth profile for the supplied phase9 suffix[6,10,10,6], fifth10 and sixth14. The phase10 inlet f=1 stays an explicit premise, supplied by the separately reviewed UpperTailTenRefinement only after that source is compiled.

## Eighteen arm

Assume y=10,q=18,e=0,t=1. Again p<=9. Suppose p=9. Then a=0; the relevant phase9 reverse carries are both1. Odd9 gives p10=9 and q10=17. Since the right neighbor y10<=2, its phase10 reverse carry is0; the reverse carry beside p10 is1. Therefore q11=(17+f)%10+(9+1)%10=7+f<=8. The next actual low carry is t=floor((q11+L(11,1))/10)=0 because L(11,1)<=1. This contradicts t=1. Thus p<=8.

The public endpoint retains e=0 explicitly and obtains t=1 from the accepted Sixth profile. It preserves the SAME positive304*k return, width>=7 and supplied tail; no assumption of one lap, occurrence or realizability is added.

## Finite evidence

The frozen independent-from-Lean local evaluator checked1216 assignments: two choices of q,19 bounded p values and32 assignments to five actual free carry ports.160 assignments satisfy the fourteen-arm premises, giving exactly p=4,...,9 and20 distinct(p,a,b) fibers.256 assignments satisfy the eighteen-arm premises, giving exactly p=0,...,8. There are zero counterexamples. This is computational evidence, not Lean acceptance or a construction of an actual return.

Existing q13 implies seventh>=10 remains reused from the current Seventh source. This work adds only the two missing q14/q18 bounds. It does not prove universal fifth10 exclusion or P196.
