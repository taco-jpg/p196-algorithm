# Independent neighbor-fifth scalar source review

Status: SOURCE_REVIEW_ONLY. No native compilation, replay, new enumeration,
or acceptance is claimed by this review.

Reviewed source and complete imported audit:
https://github.com/taco-jpg/p196-algorithm/commit/e1f89f7aa142e07fe7ef94e17caa4e25e8d91c87
Source blob: 0d7d0ca7e867c45f5f1a78b81fa0d298320d2e34.
Audit blob: 99dce3142b6ff1fe41cab2036957dace0e0c1c01.
Public endpoints: OuterElevenNeighborFifthScalar.ten_fifth and eleven_fifth.
The original accepted ThirdData definition was read directly from the
accepted Trace27 base; it is unchanged.

## Finding

No concrete mathematical, carry-overlap, or full-type mismatch was found.
Both original Lean sources remain unchanged and require their actual
strict compilation, same-object official replay, and full-type/axiom audit.

## Fourth-column cases

The existing thirteen-row subset was filtered by the literal excluded
fourth-Q list. No inverse census was recomputed.

For U3=10, original indices511,512,513,515 give respectively
(T3,R3,Q3,h,k,j):
(1,3,7,0,0,1), (1,4,8,0,1,0),
(1,4,9,0,1,1), (2,5,11,1,0,1).

For U3=11, original indices520,521,522 give:
(3,8,16,0,1,0), (3,8,17,0,1,1), (4,9,18,1,0,0).

These are exactly the four and three disjuncts in the Lean source.
From ThirdData with U3=10, the elementary relations are
T3=1+h, R3=2*T3+1+k, Q3=2*R3+j.
With U3=11 they are T3=3+h and the same next two relations, subject to
R3+j<10. The excluded Q3 values remove exactly the omitted branches.

## Fifth-column overlap and ranges

The incoming fifth low carries are100:
(U3+1)/10=1, (T3+1)/10=0, and R3/10=0.
FifthData uses precisely these three low carries. Its h,k,j arguments
remain the same reflected carries that occur in the preceding FourthData;
the new hn,kn,jn are separate deeper reflected carries.

For the first three fourth10 tuples, h=0 forces x<=9. At x=0, the h=k=0,
j=1 tuple contradicts v+jn>=10; the k=1 tuples contradict y+kn>=10.
Thus x>=1.

For the last fourth10 tuple, h=1,k=0,j=1 together with x<=11 eliminates
x=9 and x=10. The remaining x=11 possibility forces hn=kn=jn=1,
y=4,v=9,w=9. Its fourth Q value is11, so the explicit hne premise
excludes it. No stronger incoming upper bound is silently assumed.

For fourth11, the h=0,k=1 tuples give x<=9 and y>=9. Values x<=3
would give y<=8, so x>=4. The h=1,k=0,j=0 tuple gives x>=9;
if x>=12, then y>=5, k=0 gives y+kn<10, and consequently
v=2*y+kn>=10, contradicting j=0. Hence x<=11.

Every remaining arithmetic obligation in the submitted proof contains
only Nat linear expressions and division/remainder by the constant10.
There is no variable multiplication or unsupported tactic in this draft.
This mathematical inspection does not predict a successful native run.

## Complete audit

Both hnext audit propositions equal the full FifthData body after
whitespace normalization. Each contains all12 conjuncts: six explicit
bounds and six quotient/emission equalities. The fourth-data specialization,
excluded list, ten-case conditional w!=9 premise, ten-case x<=11 premise,
all quantified variables, and exact conclusions are preserved.

The physical transport and future-state hypotheses remain separate work.
This review supplies neither their proofs nor a complete P196 verdict.
