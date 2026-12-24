# Even fourth coefficient continuation

Status: PRELIMINARY_SYMBOLIC_ARGUMENT; no endpoint proof or compiler claim. No mathematical census or native execution occurred. Work paused here to prepare the executable existing third-zero dependency bundle.

For an actual root18,16,0,2*a followed by arbitrary finite T, the existing closing record gives W74=10,8,0,0,B and Z75=6,9,8,0,C with actual reverseCarry(C,0)=0. An empty C would force empty B by accepted_length; the actual phase74 terminal is1, while the required terminal is2. Thus C has a source cell.

Writing C=x::D, exact phase75 output equality is2*a=2*x+k, with k=exitCarry D.reverse0 in0..1 and x+k<=9. Parity fixes x=a and k=0. The actual remainder is aligned D00 ++[4+exitCarry D0].

If D=b::A, the next root coefficient e satisfies e=2*b+r, with r=exitCarry A.reverse0 and b+r<=9. Exact adjacent phase74 source cells u,v and actual remaining carry j give
 a=u%10+(u+(v+j)/10)/10,
 b=(v+u/10)%10+(u+(v+j)/10)%10.
For a<=9, splitting u<=8,u=9,u>=10 gives a<=b+1, hence2*a<=e+2.

If D=[], the root remainder is[4]. The actual phase74 source also has a single cell u after10,8,0,0. Its true terminal equation is u/10+(u+1)%10=2, forcing u=1 or10. The same frame then gives a=1 or2, so2*a<=4+2 also holds. Hence the proposed unconditional endpoint has an actual fifth cell e and2*a<=e+2.

Potential strict sharpening, NOT established: equality e+2=2*a forces b+1=a,r=0. Adjacent phase74 equality forces u=a+9,v=9,j=0. Six exact cuts would give window B1 1[exitCarry B1][9][]=A++[2], with exitCarry B.reverse1=0. A dual finite-tail induction appears to force exitCarry A.reverse0=1, contradicting r=0: the empty source contradicts its high exit0; source9 propagates the exact same state; any source below9 emits>=10. This would yield2*a<=e+1. This induction and its physical bridge remain proof obligations, with no claim that the proposed endpoint has compiled.
