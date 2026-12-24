# SAME-history fifth-column derivation

Status: SOURCE_ONLY_UNCOMPILED for the forward fifth-column theorem; backward implications remain exploratory. No native execution, new seed search, or accepted fifth-column claim. Consume the exact FourthChain7114 result accepted at run51678482564. The explicit Q3 set belongs to the separate future-product producer. This source uses W>=5 和 retains all actual C,D,E,F,Q rows/cuts.

Put X=C4,Y=D4,Z=E4,U=F4; a=carry C(W-5), b=carry D(W-5), c=carry E(W-5), d=carry F(W-4). Every coefficient is at most18 和 every inlet is binary. FourthChain gives carry C(W-4)=1 和 low carries C4=D4=1. Original physical equations:

```
1=(X+a)/10
Y=(X+1)%10+(X+a)%10
carry D(W-4)=(Y+b)/10
Z=(Y+1)%10+(Y+b)%10
carry E(W-4)=(Z+c)/10
U=(Z+E3/10)%10+(E3+carry E(W-4))%10
carry F(W-3)=(U+d)/10
```

E3 above is the fourth coefficient; carry E3=0 yields the low carry at4 as E3/10. Every high cut remains the original recursive carry.

| Existing fourth tuple C3,D3,E3,F3,Q3 | Derived C4 restriction |
|---|---|
|16,14,9,9,9|11<=C4<=14|
|17,16,13,3,8|10<=C4<=13|
|17,16,14,4,9|14<=C4<=17|
|18,18,18,8,17|C4=14 or16|
|18,18,18,8,18|14<=C4<=18|

Thus10<=C4 follows from the same case proof. For case16, D high quotient0 gives Y<=9, E high quotient1 gives Z>=9, hence Y>=4 和11<=X<=14. For case17/Q8, the E quotient 和 F emission force Z in[5,8] or[14,18], then Y in{2,3,6,7,8}, then10<=X<=13. For case17/Q9, they force Z in[0,4] or[9,13], then Y in{9,10,11,14,15,16}, then14<=X<=17. For case18/Q17, they force Z in{0,9}, Y in{9,14}, 和 X in{14,16}. Case18/Q18 retains14<=X<=18.

The accepted first-12 seed1997890510 control has A639 with A4=12,B4=6,C3=16,C4=13. It survives; no generic contradiction is claimed. Existing local checkpoint search found no earlier fifth-column theorem in this scope. The earlier FourthChain compile failure was a private-binder linter issue.

Further exploratory backward algebra, outside the immediate theorem: the actual B growth equation 和 quotient give B4 in[4,7]or[13,16] when C3=16; in[2,5]or[11,14] when C3=17,Q3=8; in[6,9]or[15,18] when C3=17,Q3=9; in{5,7,14,16} when C3=18,Q3=17; in[5,9]or[14,18] when C3=18,Q3=18. For B1279/C3=18 the fourth table fixes its high inlet0, deleting the large alternatives. Combining all three supplied A branches in the sparse C3=18,Q3=17 case gives prospective A4 in{2,3,7,8,12,13}. A639 contributes12/13, A6314 contributes2/3, 和 A689 contributes2/3/7/8. These backward deductions remain unformalized. No predecessor before A is inferred.

The complete forward theorem is now in FifthChain7114.lean.txt, with a full22-binder expected-type/axiom audit. Its direct import is the accepted FourthChain7114 module. No native acceptance is claimed. For the exploratory backward equations, L>=5 must hold before querying B4 or A4; W>=5 alone does not supply that guard. With the additional predecessor context, C symmetry at W=5 would give C1=C3, contradicting C1=10 和 C3>=16, so a future adapter can derive W>=6 before using L=W-1. This guard is not needed by the forward theorem beyond its explicit W>=5.
