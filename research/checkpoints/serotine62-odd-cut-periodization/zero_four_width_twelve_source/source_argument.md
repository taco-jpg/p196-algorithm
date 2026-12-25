# ZeroFourWidthTwelve — exclusion of the next exact width

Status: SOURCE_ONLY_UNCOMPILED. This new source has one public endpoint and a complete intended-type audit. No compiler, kernel replay, imported audit, enumeration, inverse search, or orbit census was run. The execution workspace was offline while this source was authored; complete texts were preserved in functions memory and immutable Git blobs, not claimed to have been written to a live local path.

## Complete public contract

`P196.Actual196NongrowthAdjacency.ZeroFourWidthTwelve.same_history_width_ge_twelve` retains exactly the original predecessor frame:

- P is Admissible at width K, with the original K>=4 premise.
- U is literally nextColumns P K; L is literally nextWidth P K.
- The same U, T U L, and R U L each have terminal carry0.
- The same Q U L has Q0=11, Q1=0, Q2=4; U1=7 and U2=10 or11.
- The same Q grows; its actual successors A and B at width L+1 are nongrowth rows.
- The same actual second coefficient S2 is at most9.

The conclusion is 12<=K. No additional width premise, independent row, replacement carry, whole-S smallness premise, or final-palindrome premise is introduced.

## Reuse and exact center filtering

The unchanged public Width theorem supplies 11<=K. The new proof excludes K=11 and then uses the discreteness of Nat to conclude12<=K.

Under K=11, the unchanged predecessor theorem supplies carry P 11=1, so the actual U width is exactly L=12. The unchanged SixthCases theorem gives its six correlated necessary alternatives. At this width, the inward carry at L-6 is the actual carry at6.

Write x=U5, d=carry U 5, t=T5, e=carry T 5, a=carry U 6, and b=carry T 6. Original admissibility bounds d,e by1. Actual carry recursion and the original U->T emission give
a=(x+d)/10,
t=(x+d)%10+(x+a)%10,
b=(t+e)/10.

The proof deliberately needs only these original bit bounds, not a separately assumed common low-carry profile. Four SixthCases alternatives contradict the first recurrence immediately. The second group's x=9,a=1 alternative forces d=1, then t=0, so b=0, contradicting its required b=1. The remaining alternative belongs to the first fifth group and has Q4=4,Q5=5.

The scalar helper `centre_filters_sixth` records precisely this filtering. Its inputs are bound back to actual U/T carries and the actual original emission in `width_eleven_impossible`.

## The same width12 Q and its actual growth

At this stage the same admissible Q has width12 and prefix
(Q0,Q1,Q2,Q3,Q4,Q5)=(11,0,4,14,4,5).
Original symmetry gives Q6=Q(12-1-6)=Q5=5.

Carry recursion gives the low carries at indices1 through7:
(1,0,0,1,0,0,0).
The original reflected carry transitions then give carries at indices8 through11:
(0,1,0,0).

The original delayed-growth identity and growth emission now give the actual A prefix:

| Index | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| A coefficient | 2 | 2 | 4 | 9 | 9 | 9 | 10 |

This is the helper `growing_twelve_prefix`. It does not create a new finite row or use a lookup table.

## The width13 center forces S2=18

A is admissible at its actual width13 by the original successor theorem. Its low carry at6 is0. Since A6=10, its carry at7 is1. The reflected transitions give carries A8,A9,A10=1 and A11,A12=0.

The actual A->B nongrowth emissions give:

| Index | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| B coefficient | 4 | 4 | 9 | 9 | 9 | 9 | 0 |

The center calculation uses the exact equality 13-1-6=6, so both contributions to B6 use A6 and the SAME carry A6. Both emitted digits are0; hence B6=0.

B's low carries through7 are0. Its reflected transitions then give B8,B9,B10=0. The original B->S nongrowth emission at index2 is therefore
S2=(9+0)%10+(9+0)%10=18,
contradicting the unchanged input S2<=9.

The helper `ten_centre_forces_eighteen` contains these exact original-function calculations; `twelve_column_future_second` composes them with the actual growth. No missing temporal law or outgoing edge is added.

## Bound source/API dependencies

The sole direct import is
P196.Actual196NongrowthAdjacency.ZeroFourSixthCases,
source SHA256 07b7fd6282681c7d7f78f14a68ad32efb90d207c6eae5c99a7b7adf66ee7518b.
Its full audit is b69f28fd18f932a872f6b3c14d7a3551ed745923dd78407891af54af2f658efb, and its completed independent source review is 0db6ee071c2715bc45622f57be59b82af140bd4548e604387c75095736967a19.

Public results used directly:

- ZeroFourSixthCases.same_history_correlated_sixth.
- ZeroFourWidth.same_history_width_ge_eleven, source b7b3ca1f63b0e2f5094073c6e1e973450a73d8d82aaa3a304281ba368a6c40e9.
- ZeroFourWithPredecessor.same_history_with_predecessor, source cba5bb3a07aa2261cbc2fa2a29eba27541bb06e551b8c76fddcc75d83317bbe5.

Original carry, admissibility, symmetry, delayed growth, and emission APIs remain bound to Foundation source ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57. Original T/R/Q definitions remain bound to OuterElevenSupport source 5b3fce97f0485b9d0671730e112a797849a8d173bfbb0bb7f336141b44171b9f.

All existing sources are unchanged. This source binding does not promote any prerequisite or this theorem to native acceptance; such acceptance requires actual verification receipts.

## Audit and scope

The imported audit has one silent example asserting the full intended type and one qualified #print axioms line. There are no placeholders, custom axioms, native_decide, unsupported by_contra, or standalone theorem prints. The numeral decide calls prove only closed index/width inequalities. Omega appears only in the isolated center-filter and elementary contradiction/width helpers.

This is a necessary width restriction for the stated coupled zero-four frame. It does not assert actual196 ancestry, realizability at any remaining width, an arbitrary zero-arm exclusion, or resolution of P196. No native gate, controller, workflow, ref, or frozen source was modified.
