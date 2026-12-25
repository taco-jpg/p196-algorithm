# Sixth-column obstruction for the same zero-four history

Status: SOURCE_ONLY_UNCOMPILED. Two complete Lean endpoint drafts 和 their imported-type examples are saved. No native compilation, replay, imported audit, enumeration, or inverse census has occurred. The current six-module gate is unchanged.

## Exact endpoints

`P196.Actual196NongrowthAdjacency.ZeroFourSixth.eighteen_nine_future_second` uses one admissible Q of width L>=6 with the literal prefix Q(0..5)=11,0,4,14,18,9. Q grows to its actual A of width L+1; A 和 B do not grow. The conclusion is the exact actual output S(2)=18. There is no smallness premise on S in this endpoint.

`P196.Actual196NongrowthAdjacency.ZeroFourSixth.same_history_sixth_excludes_eighteen` keeps the same original predecessor frame, with the explicit boundary K>=6. Its public type defines U=nextColumns P K 和 L=nextWidth P K. The same U/T/R nongrowth steps, Q prefix conditions, Q growing future, A/B nongrowth, 和 S(2)<=9 remain the premises.

The result retains the previous fourth tuple (3,14,1,1,0) 和 only these two fifth tuples:

| P(4) | U(4) | Q(4) | carry U (L-5) | carry T (L-5) | carry R (L-5) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 15 | 4 | 0 | 1 | 1 |
| 6 | 16 | 13 | 1 | 0 | 0 |

The previously necessary third tuple (7,17,18,0,0,1) is excluded.

The sole direct import is frozen `ZeroFourFifth`, source SHA256 `420c1aa1023bb9801b8c1f05d7574e9dc5313e223e0536b7548e1a8ea608da77`, independent source review `fb785c23ffd0ae9e3247c5cb193a6efd2b29862f2cc50fcf99e47ae19f00d75d`. This dependency remains source-only, without native acceptance. Existing public same-history results 和 original Foundation/Support APIs are reused unchanged.

## The exact future output

Let W=L+1, A=nextColumns Q L, 和 B=nextColumns A W. All rows 和 carry functions are the original ones.

Set e=carry Q(L-5). Its original carry bound gives e<=1. The reflected Q transition at column4 gives carry Q(L-4)=(18+e)/10=1. Successive outward transitions give carries at L-3,L-2,L-1 equal to1,0,0. The actual low carries 和 delayed overflow digits then give A(0..4)=2,2,4,9,14 和 A(5)=8+e, so 8<=A(5)<=9. In particular, A's actual low carry at5 is1.

Write k=carry A(W-5), c=carry A(W-6), l=carry B(W-5), 和 d=carry B(W-6). Every quantity is an actual original carry bit. The original A transitions give high carries at W-4,W-3,W-2,W-1 equal to1,1,0,0. Its nongrowth emissions give B(0..3)=4,4,9,9 和 B(4)=8+k.

The actual column5 equations are

```text
k = (A(5)+c)/10
B(5) = (A(5)+1)%10 + (A(5)+c)%10
l = (B(5)+d)/10.
```

If k=1, the bounds force A(5)=9,c=1,B(5)=0,l=0. If k=0, l<=1 already holds. Thus k+l<=1 in both cases. The original reflected B transition at4 gives carry B(W-4)=(8+k+l)/10=0. The next outward transition gives carry B(W-3)=(9+0)/10=0.

B's actual low carry at2 is0 because B(0)=B(1)=4. Its original nongrowth emission at2 is therefore S(2)=9+9=18. This argument retains the inward carries c,d as the SAME actual functions; no independently chosen carries or completion are introduced.

## How the third fifth case forces Q(5)=9

The third frozen fifth case gives P(4)=7,U(4)=17,Q(4)=18 和 reflected U/T/R carries at L-5 equal to (0,0,1). Let du,dt,dr be the actual low carries at4. Original nongrowth emissions give

```text
T(4) = (17+du)%10 + 7
R(4) = (T(4)+dt)%10 + T(4)%10
18 = (R(4)+dr)%10 + (R(4)+1)%10.
```

Together with the original bit bounds, these force du=dt=0,dr=1,T(4)=14,R(4)=8. Thus the actual low carries at5 are (1,1,0).

P(4)=7 makes its actual low carry at5 zero. Its delayed digit at4 is 7+carry P(K-5), so the original growing emission gives U(5)>=7. The zero reflected U carry at L-5 also gives U(5)<=9. A value at most8 would emit T(5)>=15, contrary to its reflected carry zero.

Consequently U(5)=9,Uhigh6=0,T(5)=9,Thigh6=0,R(5)=9,Rhigh6=1. The actual R emission then gives Q(5)=9. Applying the exact future-output theorem gives S(2)=18, contradicting the original S(2)<=9. Only the first two fifth tuples remain.

## Boundaries 和 verification status

The generic future endpoint assumes L>=6 before accessing Q(5). The history endpoint assumes K>=6 before accessing P(5). It derives the actual growth carry through the existing public predecessor theorem, then uses the literal definition L=nextWidth P K to obtain L=K+1. Every later column5 call is therefore within its original width.

The delayed indices use K-1-4=K-5, while the column5 reflected transitions use L-1-5=L-6 or W-1-5=W-6. All low 和 high carries remain evaluations of the original functions. The separate short-width obstruction is neither assumed nor imported by this module.

Both complete intended theorem types appear in the imported audit. Its only printing commands are the two `#print axioms` commands. The source contains no `sorry`, `admit`, custom axiom, `native_decide`, or unavailable `by_contra` tactic. All nontrivial scalar arithmetic is isolated from the physical function context.

These statements are necessary restrictions; no realizability, actual196 ancestry, full zero-arm exclusion, or P196 resolution is claimed. The original2393 table 和 all inverse/orbit censuses remain untouched. The earlier partial source checkpoint is superseded by the complete two-endpoint source, with no claim that either version was compiled.
