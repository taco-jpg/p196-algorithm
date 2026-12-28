# SevenThreeSixteenIncoming — source argument

Status: new authored source, not compiled or admitted. The argument concerns the supplied physical edge only.

Let s be admissible of width LS, let s → r be the supplied PhysicalStep, and let r have prefix [7,3,16]. Public physical admissibility gives admissibility of r. The accepted prefix width theorem gives LR ≥ 5, hence LS ≥ 4 by the exact nextWidth relation.

## Excluding growth

Write X=s(0), H=carry s(LS−1), and K=carry s(1). The same-row transitions give K=X/10 and 1=(X+H)/10 in the growth case. The outer emission is 7+10K=X+1. With X≤18 and H≤1 these imply X=16 and K=1. The shifted second emission would be 3=(s(1)+1)%10+(16+H)%10. Its last term is 6 or 7, a contradiction. Thus s is nongrowing and LR=LS.

## Exact incoming columns

At column zero the reflected quotient is zero. Both remainder arguments are below10 and the emission7 becomes 2X+H=7. Since H is a bit, X=3,H=1, and the first low carry is zero.

At column one the previous reflected carry is one and the low inlet is zero. The equations are 1=(X+H)/10 and 3=X%10+(X+H)%10. H=0 makes the emission even. For H=1, the crossing value X=9 emits9; all remaining allowed values give 2X−19=3. Hence X=11,H=1 and the second low carry is one.

At column two both the low inlet and the previous reflected carry are one. The equations are 1=(X+H)/10 and 16=(X+1)%10+(X+H)%10. For H=0, the allowed interval10≤X≤18 gives the odd value2X−19. For H=1, X=9 emits0; otherwise2X−18=16. Thus X=17,H=1 and the third low carry is one.

All X and H values belong to the SAME recursively computed s. Its prefix is [3,11,17], low ports are(0,1,1), and reflected ports are(1,1,1).

## Width and caller

The common width is at least5. At width5, column2 is the symmetry center of admissible s and must be even. Its value17 contradicts this, so LS≥6 and LR≥6. No stronger width is asserted by the generic theorem.

The public caller has exactly s,r,LS,LR,haS,sr,prefixR. The result retains all caller propositions, target admissibility, equal widths, nongrowth, the entire source prefix, all six ports, and both width bounds. No older word, orbit occurrence, or additional premise is introduced.

Only the three existing Foundation/PrefixObstruction/PhysicalTransport sources are imported. The old FourteenSeven public cover treats emitted second0 or4 and does not supply second3. The five private Nat lemmas and the full7 composition are new author work. Scalar corroboration is separate from Lean compilation. All original acceptance descriptors are reused without object acquisition or replay.
