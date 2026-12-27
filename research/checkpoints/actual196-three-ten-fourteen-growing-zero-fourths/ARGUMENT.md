# SAME growing-bit-zero fourth columns

Status: SOURCE_ONLY_UNCOMPILED. Independent source review and native verification remain pending.

Public endpoint: P196.Actual196NongrowthAdjacency.ThreeTenFourteenGrowingBitZeroFourthProfile.actual196_three_ten_fourteen_growing_bit_zero_fourths.

The complete parent statement is recovered literally by removing one192-byte conclusion extension. Its nine callers are unchanged. The extension occurs only inside the existing u=0,e=1 growing arm, after b7=0 and the SAME p7/q7 witnesses. Every other arm is returned unchanged.

## Local derivation

Use q,p,r,s for the retained column functions of q7,p7,r7,s14. Their widths are N-1,N,N,S, where N+1=S and N>=6. All three column3 joins come directly from the already supplied complete physical maps. Write P=p(3), R=r(3), T=s(3), j for the q reflected carry3, and h for the r reflected carry3.

The growing q-to-p equation and the retained q(2)=2, q low carry3=0 and j<=1 give
\[
P=(q(3)\bmod10)+2+j\le12.
\]
The p reflected carry3 equals1, so
\[
1=\lfloor(P+c_p(N-4))/10\rfloor.
\]
Its remaining carry is at most1; therefore P>=9. Since p low carry3=1 and P<=12, its low carry4 equals1.

The nongrowing p-to-r equation becomes
\[
R+20=2P+1+c_p(N-4),
\]
hence R<=6. The r reflected carry satisfies
\[
h=\lfloor(R+c_r(N-4))/10\rfloor=0.
\]
The growing r-to-s delayed digit uses r(2)=5 and this exact reflected carry3. Its low carry3 is0, so
\[
T=(R\bmod10)+5=R+5.
\]
The SAME retained s reflected carry3 equals0; its carry transition forces T<=9. Thus R<=4 and5<=T<=9. Substituting R<=4 into the nongrowing equation gives P<=11.

The exact extension is
\[
h_7=0,\qquad9\le p_7(3)\le11,\qquad r_7(3)\le4,\qquad5\le s_{14}(3)\le9.
\]
Each row value denotes its original folded column sum at its original width. No digit representation, width, clock, mode, or predecessor witness is substituted.

## Formal implementation and remaining obligations

The private helper consumes the five existing Foundation APIs recorded in INPUT_BINDINGS.json. The public wrapper calls the exact growth-refinement parent once, retains its complete existential witnesses, returns the nongrowing alternative unchanged, and applies the helper using the three original column-map instances.

The source does not establish actual occurrence, unrestricted prefix exclusion, a global invariant, original196 entry, or a P196 resolution. The fixed FIVE104 native selection is unchanged. This later source requires independent full source/API review, strict compilation, official same-object replay, and its complete imported type/axiom audit.
