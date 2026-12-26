# Original head-four, high-third fourth-cell restrictions

Status: complete proposed Lean sources, not compiled or kernel accepted. Every
physical premise is the same full original ReturningNeutralRightCap (fixedCarry 0)
Q. The result is necessary pruning; it is neither a complete head-four exclusion
nor a witness or exact196 entry.

## Original-row interface

Write V_t and W_t for the third and fourth cells of Q t. Write D_t for the reverse
exit after its third cell and E_t for the reverse exit after its fourth cell.
Thus D_t=(W_t+E_t)/10, with both exits at most one and each cell at most eighteen.
No suffix receives a Returning predicate.

FourThird03 supplies u=9, the original head sequence 4,14,9,9,9,9,9,9,9 through
phase eight, second sequence 9,14,9,9,9,9,9,9 through phase seven, and pair exits
1,0,1,0,0,1,1,0. The new adapter projects the original third and fourth equations
on phases zero through six without changing these rows.

The actual moving edge seven gives
s8=(V7+1)%10+(V7+D7)%10.
The original phase-eight row has head nine. The existing local certificate from
original rows eight through twelve gives s8 in [4,5,6,7,9]; only 4<=s8<=9 is used.
This is a local five-row consequence of the full original return, not a returned
peeled tail or an identification of the three 76-row laps.

## Third fifteen

The exact third equations give
V1=5, V2=11+D1, V3=1+D1,
V4=3+2*D1+D3, V5=13+2*D1+D3,
V6=6+4*D1+2*D3+D5, V7=V6%10.

If D1=0, the phase-six high quotient forces D3=D5=D6=1. Hence V2=11, V3=1,
V4=4. The original first fourth cell W1 is at least five. Its low quotient
gives W2=2*W1+E1>=10, so D2=1 and W3+7=W2. The high D3 quotient forces
9<=W3<=11. Values W3>=10 would give W4<=3, D4=0, W5<=7, contrary to D5=1.
Therefore W3=9, W2=16 and W1=8.

If D1=1, then V2=12, V3=2, W1<=15 and W2<=11.
For D3=1, the original phase-two equation and quotient give W2 in [6,7,8],
hence W1 in [13,14].
For D3=0, V7=D5 and the moving equation gives s8=1+2*D5+D7. The lower bound
four forces D5=D7=1. The phase-six fourth equation and D7=1 then give
W6 in [7,8], W5=13, W4 in [8,17], W3 in [4,8], W2 in [1,5,10],
and W1 in [10,12,15]. Each preimage is proved in a separate small scalar lemma.

Thus W1 is in [8,10,12,13,14,15]. At the original root,
D0=(w+E0)/10 and W1=(w+1)%10+5+D0.
The three regions w<9, w=9, and w>=10 retain both decimal wraparound branches
and yield
w in [2,4,6,7,8,11,13,15,16,17,18].

## Third sixteen

The initial equations give
V1=6, V2=13+D1, V3=3+D1, V4=7+2*D1+D3.

Suppose D1=0. Then V5=17+D3, V6=14+2*D3+D5 and V7=4+2*D3+D5.
The actual moving equation gives s8=9+4*D3+2*D5+D7. Its upper bound nine forces
D3=D5=D7=0. Meanwhile W1>=6 and D1=0 imply W2>=12 and D2=1. The next
original equation gives W3+5=W2, so W3>=7. The low D3 quotient gives
W4=2*W3+E3>=14 and D4=1. The next equation gives W5+2=W4, contrary to D5=0.
This eliminates D1=0 without evaluating a root.

For D1=1, the phase-four low quotient forces D3=D4=0. Here V2=14, V3=4,
and W2<=13. The low fourth quotient and W4=2*W3+E3 imply W3<=4.
The original phase-two equation then forces W2=9, whence W1=9 or W1=14.
The root equation W1=(w+1)%10+6+D0 with D0=(w+E0)/10 yields
w in [2,7,11,16].

## Prescribed compatible terminal sets

For the original width-seven row [4,9,v,w,d,e,4], the accepted signed charge is
(v-w+d-e-1) mod 11 = 1.
With d in [1,3,5,10,12,14] and e in [1,10], scalar charge filtering gives:
- v=15: w in [2,4,6,8,11,13,15,17].
- v=16: w in [7,16].

The earlier 3880-byte derivation draft omitted w=8 from the first terminal set.
That proposed filter was corrected before this complete source freeze. In
particular, v=15,w=8,d=5,e=10 satisfies the signed scalar congruence. This is an
arithmetic consistency check, not a root or trajectory evaluation. The earlier
draft is preserved by its original SHA-256 cda2bcdcab61465f67129add0e65a5f26b940f26938b490d58df78e094e455aa;
no claim is made to recover its exact unavailable body.

## Verification boundary

The scalar source contains ordinary Lean proofs and small quotient/modulus
splits. The original-row adapter reuses twelve exact private APIs by term aliases,
including the original phase-seven moving equation and the phase-eight local
certificate. No compiler, normalizer, literal root, solver, census, trajectory,
archive, native run, claim or activation was invoked in preparation.

The new two-module registry lists five endpoints: two scalar soundness consumers
and three original-Q consequences. All new kernels and the current pending
parent kernel scope remain held for root. The previous low-third source is
unchanged and remains a separate family.
