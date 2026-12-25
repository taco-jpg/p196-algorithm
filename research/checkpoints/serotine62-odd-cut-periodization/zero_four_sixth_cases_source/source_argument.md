# ZeroFourSixthCases — same-history correlated sixth coefficients

Status: SOURCE_ONLY_UNCOMPILED. The two complete intended statements and their imported-type audit are present. No Lean compile, kernel replay, imported audit, old enumeration, inverse search, or orbit census was run for this source.

## Exact scope

The generic endpoint `shared_future_sixth` uses one original admissible row Q of width L >= 6. Its actual prefix is Q0=11, Q1=0, Q2=4, Q3=14, with Q4=4 or13. The actual terminal carry of Q is1, and the two actual subsequent rows A=nextColumns Q L and B=nextColumns A (L+1) have terminal carry0. The smallness premise refers to the SAME actual row S=nextColumns B (L+1), at S2.

Its conclusion is the correlated alternative
- Q4=4 and Q5 in {5,9,14};
- Q4=13 and Q5 in {5,14}.

The main endpoint `same_history_correlated_sixth` retains the original predecessor input P, width K >= 4, and exactly the same twelve history/future premises as ZeroFourFifth. U is defined by nextColumns P K and L by nextWidth P K. T, R, and Q are the original successive nongrowth rows from OuterElevenSupport. It retains 11 <= K and the existing fourth tuple (3,14,1,1,0), and correlates each remaining fifth tuple with the new sixth tuple.

The fifth tuple is
(P4,U4,Q4,carry U (L-5),carry T (L-5),carry R (L-5)).
The new sixth tuple has FIVE coordinates:
(U5,Q5,carry U (L-6),carry T (L-6),carry R (L-6)).

| Existing fifth tuple | Necessary sixth alternatives |
| --- | --- |
| (5,15,4,0,1,1) | (6,9,1,0,1), (7,5,0,1,1), (7,9,1,1,1), (8,14,1,0,0) |
| (6,16,13,1,0,0) | (9,5,1,1,1), (11,14,0,0,0) |

These are necessary alternatives on the same physical history. Neither endpoint asserts that each alternative is realizable.

## Actual future equations

The original carry recursion, reflected carry transition, delayed output identity, and growth emission give the fixed A prefix
(A0,A1,A2,A3,A4)=(2,2,4,9,9)
for either Q4=4 or Q4=13.

The new sixth output is obtained directly from the same actual carries:
A5=(Q5+(Q4+1)/10)%10+(Q4+e)%10,
where e=carry Q (L-5)=(Q5+gamma)/10 and gamma=carry Q (L-6). Both e and gamma are bounded by1 using the original admissibility carry bound.

The actual low carries of A through index5 are0. Put
k=carry A (W-3), p=carry A (W-4), eA=carry A (W-5),
l=carry B (W-3), r=carry B (W-4), eB=carry B (W-5),
where W=L+1. These are actual shared values, not separately selected witnesses.

The source derives:

- k=(9+p)/10, B3=9+(9+p)%10, l=(B3+r)/10;
- p=(9+eA)/10, B4=9+(9+eA)%10, r=(B4+eB)/10;
- S2=(8+k)%10+(8+k+l)%10.

All six carries are at most1. The smallness condition S2<=9 forces k=l=1, then p=r=1, then eA=eB=1 and B4=9. The private scalar lemma `two_nines_force_inner_pair` proves the needed inner pair; `two_nine_future_high5` binds every variable back to the original row/carry functions.

At index5 let a=A5, alpha=carry A (W-6), b=B5, beta=carry B (W-6). The actual next pair obeys
1=(a+alpha)/10,
b=a%10+(a+alpha)%10,
1=(b+beta)/10.
The growth expression gives a<=14, while alpha,beta<=1. The isolated arithmetic lemma `two_inner_ones` yields a=9 or14.

For Q4=4 the growth expression reduces to a=Q5%10+4+e. With e=(Q5+gamma)/10 and Q5<=18, this yields Q5=5,9,or14. For Q4=13 it becomes a=(Q5+1)%10+3+e, whose upper bound excludes a=14; the same original carry relation yields Q5=5 or14.

The two future-prefix helpers are new source-level integrations because the corresponding shorter-prefix implementation helpers in frozen ZeroFourFifth are private. No private dependency name is imported or used. The frozen public Fifth, Sixth, Width, and Refined theorems are reused for their existing conclusions.

## Correlation with the original past

The reviewed Refined endpoint first provides the two surviving fifth tuples and 11<=K. The proof reuses the existing predecessor-growth conclusion; no predecessor classification is repeated.

For either fifth tuple, the three actual column4 emission equations and carry-bit bounds imply
carry U 5=1, carry T 5=1, carry R 5=0.
This is exactly the consequence formalized by `fifth_profile_low5` and transported by `actual_sixth_relations`.

Writing x=U5, y=T5, z=R5, q=Q5 and
a=carry U (L-6), b=carry T (L-6), c=carry R (L-6),
the same actual column5 equations are
Uhigh5=(x+a)/10,
y=(x+1)%10+(x+a)%10,
Thigh5=(y+b)/10,
z=(y+1)%10+(y+b)%10,
Rhigh5=(z+c)/10,
q=z%10+(z+c)%10.

The predecessor supplies the lower bound, without an independent choice of x. Since P4 is5 or6, its actual low carry at5 is0. Delayed growth at the same index gives
U5=P5%10+P4+carry P (K-5),
hence U5>=P4.

The isolated scalar lemmas `first_sixth_scalar` and `second_sixth_scalar` combine these original equations, x<=18, the actual carry-bit bounds, the appropriate fifth profile, and the generic future Q5 restriction. They give exactly the four and two necessary tuples displayed above.

## Width, indexing, and dependency boundaries

The main theorem introduces no stronger input width premise. It calls the already reviewed source-only width/refinement chain to derive 11<=K from the original K>=4 frame. The actual predecessor growth supplies L=K+1. The generic future theorem explicitly assumes L>=6 because it reads coefficient5. The proofs retain the exact reflected identities L-1-5=L-6 and W-1-5=W-6; no index collision is replaced by an independent variable.

Direct import:
P196.Actual196NongrowthAdjacency.ZeroFourSixthRefined,
source SHA256 3d9c207403337933618c6bf626b53ece735a22aa9401e5918f28b93d35dc0d0f,
full audit SHA256 ff6c9c4e601ec25670aec3421f8a85a3b1ad86032b360d69ad1641a315aa90d3.
Its research_intake source review is f8a26088035f89d99d5f36ff5c3eb73a693d3b701b0165b7f9e3bd3b399d3681. Its Sixth, Width, Fifth, and earlier new mathematical dependencies remain source-only pending controlled native verification.

Original APIs remain bound to Foundation SHA256 ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57 and OuterElevenSupport SHA256 5b3fce97f0485b9d0671730e112a797849a8d173bfbb0bb7f336141b44171b9f.

The imported audit repeats both complete intended types as silent examples and prints only their axiom inventories. All arithmetic search is confined to scalar or index helper contexts. This file changes no frozen source, workflow, native control, or verification scope. It makes no assertion about actual196 ancestry, an arbitrary zero-arm exclusion, a closed orbit, or resolution of P196.
