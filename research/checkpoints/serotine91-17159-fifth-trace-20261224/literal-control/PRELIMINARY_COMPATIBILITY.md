# Preliminary compatibility of the fixed surviving trace

Status: paper-level derivation only, not an additional Lean-verified theorem. The companion literal-control source is the formal target demonstrating compatibility of the exact surviving trace. No 2393-row computation was rerun and no new broad seed search was performed by this reviewer.

## Frozen caller data

The inspected owner92 checkpoint is2193aac8b497188fa4a9eba0f1fb081f0419f72d under research/checkpoints/serotine92-outer11-support. Filtering its existing records to Q1=2, U1=7, U2=15, U3=9 leaves zero-based records444,465,485,486,506,507,508,509. The stored producer reaches coordinate3 only: it has no U4 field and imposes no fifth-coordinate lower bound.

| Record | (T2,R2,Q2) | (T3,R3,Q3) | U/T/R high ports at L-4 |
|---|---|---|---|
|444|(10,1,3)|(9,9,18)|(0,0,0)|
|465|(10,1,4)|(9,9,9)|(0,0,1)|
|485|(10,2,5)|(9,0,0)|(0,1,0)|
|486|(10,2,5)|(9,0,1)|(0,1,1)|
|506|(11,3,7)|(0,1,2)|(1,0,0)|
|507|(11,3,7)|(0,1,3)|(1,0,1)|
|508|(11,3,7)|(0,2,4)|(1,1,0)|
|509|(11,3,7)|(0,2,5)|(1,1,1)|

All these records use the same local prefixes U0,T0,R0,Q0=(1,2,5,11), U1,T1,R1,Q1=(7,15,11,2), U2=15,U3=9, the same high ports at L-2=(1,1,0), and low ports at3=(1,1,0). Saved local records alone do not certify complete decimal realizability.

## Forward API and shared ports

The inspected forward source is9f4d4e4652c0dcdd7649919446c925c96b82540e, file research/checkpoints/serotine92-outer11-support/forward_shared_prefix/OuterElevenForwardPrefix.lean.txt, Git blob d25323f1ca612477e054089809a8e06f121ec7c7. Its canonical_1000_third uses the same canonical Q, actual terminal clock1000 and palindrome after four more steps, concluding Q2 in {7,16} and successor S prefix(2,4,9). No first-hit or no-earlier-palindrome premise occurs in that public type.

The public shared_growth_third additionally fixes the same actual product-profile cuts at1,2,3 to4,5,5. The wrapper canonical_1000_third does not export the cut3 equality; any continuation must obtain it from the actual shared profile edges. A freely chosen state5 is insufficient. The state5 outgoing labels are {9,14,15,16,17}.

Forward Q2 in {7,16} reduces the eight saved records to506-509, all Q2=7 with Q3 in {2,3,4,5}. For the same actual future high port eta=carry Q(L-4), eta<=1, the successor emission at coordinate3 is Q3+7. The same state5 outgoing constraint forces emission9, hence Q3=2 and record506. This source-emission use needs3<L; a boundary width case cannot be silently folded into it.

## Fifth-coordinate compatibility

Record506 has prefixes U=(1,7,15,9), T=(2,15,11,0), R=(5,11,3,1), Q=(11,2,7,2), U/T/R low ports at4=(1,0,0), and high ports at L-4=(1,0,0).

Write u=U4,v=T4,w=R4,z=Q4 and a,b,c for the respective actual high ports at L-5. The shared backward equations are

    (u+a)/10=1
    v=(u+1)%10+(u+a)%10
    (v+b)/10=0
    w=v%10+(v+b)%10
    (w+c)/10=0
    z=w%10+(w+c)%10
    a,b,c<=1.

The incoming bound u<=10 alone does not uniquely determine all four coefficients. The next same forward edge is still required. For the same Q high port eta=carry Q(L-5), the next forward emission is z%10+(2+(z+eta)/10)%10. Its state5 outgoing constraint forces z=7, after which the backward equations force (u,v,w,z)=(10,1,3,7) and (a,b,c)=(0,1,1). This coordinate4 source formula needs4<L.

That is a compatible surviving continuation, not a contradiction. The literal seed9300050082990931 attains it with the complete first-hit and residue premises retained. The companion one-endpoint certificate formalizes that actual realization using Foundation definitions; the present generic reduction argument remains preliminary and receives no independent proof credit.
