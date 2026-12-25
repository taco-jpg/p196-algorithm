# Same-history second-column refinement

Status: SOURCE_ONLY_UNCOMPILED. The proof preserves the original eleven assumptions and every actual witness and finite-column edge from full_leaf_middle_second_clock010.

Write U,V,R for the actual rows at t-6,t-5,t-4, with widths K,K,W=K+1. Their outer columns are 7,14,5 and their carries are 0,1,0. Let a=U1, b=V1, c=R1, z=G1, with du=carry U(K-2), dv=carry V(K-2), dr=carry R(W-2). All three deeper carries are binary.

The nongrowth U-to-V outer equation forces carry U(K-1)=0. Hence a+du<10 and the second emission is b=2a+du. The exact growing V-to-R equation gives c+10*((b+1)/10+1)=b+14+1+(b+dv)/10. Keeping b≤18 and c∈{11,12}, its three quotient regions b≤8, b=9, b≥10 give (c,b)=(11,6),(11,15),(12,7),(12,16). Finally the nongrowth R-to-G equation is z=c%10+(c+dr)%10. Together with z∈{3,4,5}, c=11 forces z=3,dr=1; c=12 gives (z,dr)=(4,0) or(5,1). The first equation then fixes a and du, producing exactly the six joined cases recorded in SYMBOLIC_CASES.json.

The full Lean endpoint returns the same u,v,r,K, their canonical actual-time statements, widths, carries, outer columns and all three complete finite-column transitions, together with the refined joined cases. No new history premise or detached tuple is introduced. The imported full type audit expands MiddleSecondCases literally. Existing source and its two public endpoints remain byte-exact after removing one appended block. This mathematical argument is not a substitute for the pending original Lean compilation/replay/axiom audit.
