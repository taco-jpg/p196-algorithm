# Sparse seventeen: the next two original columns

Status: SOURCE_ONLY_COMPLETE_UNCOMPILED, outside all active gates. No native invocation, seed search, future-adjacency proof, ordinary196 wrapper, or new predecessor is part of this lane. SparseSeventeenForward is now an accepted dependency: original run51684400477/job159767312002, strict compilation, official replay, 和 the full22-argument audit all exit0, as preserved by its owner. Accepted FourthChain7114 和 PhysicalTransport supply the remaining interfaces. This new NextColumns source still has no native acceptance.

## Same history 和 width

The only public theorem retains exactly the 22 named inputs of SparseSeventeenForward: C,D,E at width W; F,Q at width W+1; the four actual physical steps; clock0010; first-three paired coefficients31016,7114,1439,5813,10176; Q3=17; 和 W>=5. It does not replace any physical row or inward carry with an independent witness.

Accepted FourthChain7114 forces C3=D3=E3=18 和 F3=8. At width5, symmetry gives C1=C3, contradicting C1=10. At width6, symmetry gives C2=C3, contradicting C2=16. Consequently W>=7 before column6 is queried. Reflected overlaps at every remaining width are retained.

## Conditional column5 equations

When Q4 differs from18, accepted SparseSeventeenForward supplies C4=16,D4=14,E4=9,F4=8 和 actual high cuts at W-5 equal1,0,0 for C,D,E. The low carries at column5 are1,1,1,0 respectively. Write

```
X=C5, Y=D5, Z=E5, U=F5, V=Q5,
a=carry C(W-6), b=carry D(W-6),
c=carry E(W-6), d=carry F(W-5).
```

All four inlets are the original recursively defined binary carries. The accepted transport APIs give

```
1=(X+a)/10
Y=(X+1)%10+(X+a)%10
0=(Y+b)/10
Z=(Y+1)%10+(Y+b)%10
0=(Z+c)/10
U=(Z+1)%10+9
V=U%10+(U+d)%10.
```

The growing E→F reflection uses E4 和 carry E(W-5). The nongrowing F→Q reflection uses carry F(W-5). These are different physical cuts; the source preserves their identities.

## Q4=16 propagation through columns5 和6

The accepted dependency additionally fixes carry F(W-4)=0 when Q4=16. Thus0=(U+d)/10. The equations0=(Z+c)/10, U=(Z+1)%10+9, 和0=(U+d)/10 force Z=U=9,c=d=0. The Q emission then gives V=18.

These conclusions retain carry E(W-6)=0 和 carry F(W-5)=0. Actual recursion gives low E carry6=1 和 low F carry6=0. At the next column the same four scalar equations hold with Z=E6,U=F6,V=Q6,c=carry E(W-7),d=carry F(W-6). The same private lemma therefore gives Q6=18. Both applications use one consecutive physical history, including every original cut. No post-Q step is introduced.

## Q5 cannot equal1

The D quotient0 implies Y+b<10. Its actual nongrowth emission makes Z at least1: for Y<=8 the first emitted digit is positive, while Y=9 forces b=0 和 gives Z=9. The E quotient0 also bounds Z by9. If Z=9, then U=9 和 V is9 or18. If1<=Z<=8, then U=Z+10 和 V=2Z+d, which is at least2. Thus Q4≠18 implies Q5≠1 without assuming which of16/17 is Q4.

## The Q4=17,Q5=10 refinement

The same equations with V=10 rule out Z=9. In the other branch V=2Z+d, so Z=5,d=0,U=15. The D emission with quotient0 then forces Y=2,b=0. Finally the actual C quotient1, C5<=18, 和 its emission Y=2 force X=10,a=1.

The resulting linked tuple is C5,D5,E5,F5=(10,2,5,15), with actual C/D/F inlets1,0,0 at W-6,W-6,W-5. The E inlet carry E(W-6) remains free within its physical binary bound. No zero value is asserted for it.

Q5=10 remains an explicit antecedent. The corrected peer18 compatibility interface permits other successor labels, so no unconditional Q4=17→Q5=10 claim is used or exported. Peer18 owns the separate actual post-Q adjacency obstruction for the Q4=16 profile; this module supplies only its same-history backward input.

## Checkpoint 和 verification boundary

The complete physical consumer, intended statement, 和 expanded22-argument audit are saved. All three complete private scalar fragments are copied verbatim into the single public module. Static checks establish exact source/audit type identity, all22 named applications, exactly one public endpoint, 和 the absence of proof placeholders. All accepted interfaces are reused; neither the accepted fourth classification nor any forward post-profile obstruction is reproved. Independent static binding review is PASS_STATIC_BINDING at source2d4aa63f 和 audit0306b4af. It confirms the same history, width guard, both original-cut propagation instances, conditional10 refinement, 和 all22 audit arguments. The remaining obligations are strict native compilation, official same-object replay, imported type audit, 和 axiom inspection. Publication 和 gate activation remain parent-owned.
