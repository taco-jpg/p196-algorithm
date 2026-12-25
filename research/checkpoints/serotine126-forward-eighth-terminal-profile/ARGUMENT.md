# SAME-history eighth-column terminal profile

## Result and scope

The paired source is `f3786cde4381ee48b7bc66231c47ff3e9f9b698b`. It adds one public endpoint:

`P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighthProfile.nine_step_nine_nine_eighteen_eighth_tail_profile`.

The exact original eleven caller arguments are retained from the reviewed ForwardSeventh source. The four additional conditions occur after the result colon as implications: initial coefficients 5, 6, and 7 are respectively 1, 9, and 9, and row 6 coefficient 4 is 18. There is no assumption about initial coefficient 8 and no additional width, time, or carry premise.

This is a necessary profile. It does not exclude the entire selected lane, construct a realizing word, assert membership in the orbit of 196, or supply a missing global first-hit selector. The existing incoming source and its reduced-port compatibility control remain unchanged.

## Coordinates and provider boundary

For the same functions and starting width, write

- R(k) = (iterPairs s L k).2 and W(k) = (iterPairs s L k).1;
- Y(k) = R(k)(4), Z(k) = R(k)(5), U(k) = R(k)(6), V(k) = R(k)(7);
- C(k), E(k), F(k), G(k) are the actual carries at W(k)-5, W(k)-6, W(k)-7, W(k)-8.

Every index here is zero-based. V is the eighth coefficient. G is its reflected incoming cut. None of these cuts is chosen independently of its row.

The accepted ThirdAlignment API supplies initial coefficient 2 = 9 on the original six-clock restriction. The unchanged root ForwardSeventh source supplies, on the same history,

- width L >= 9;
- E(0)=E(2)=1, E(5)=0;
- F(1)=F(5)=1, F(2)=0;
- Z(6)=5 and U(6)=18.

The proof invokes the initial-upper-sixth endpoint and the seventh-tail endpoint with their exact original eleven arguments, then applies their conclusion-side guards. ForwardSeventh remains source/API reviewed and native pending. Its exact pair is 14963f9d079cdf942729aa293b18b0fcc286cec4 and genuine peer is a56efce95a3f28743b038d5cd962ed3dcd950af7.

The qualified GrowingNineUpperCutBoundary provider was reported originally accepted by root in run 51844442989. Its original evidence locator is retained separately from the historical source review and from original-object custody. No log, object, artifact, or original proof was fetched or rerun for this source.

## Small-column preparation on the same rows

The exact initial prefix is [7,4,9,9,9,1,9,9]. The original actual cut equations first give C(0)=0 and F(0)=1. Direct nongrowing and growing emissions give:

| Row k | Z(k) information | U(k) information | actual low carry at column 7 |
| --- | --- | --- | --- |
| 0 | 1 | 9 | 0 |
| 1 | 3 | 9 | 0 |
| 2 | 12 | 13 | 1 |
| 3 | 5 <= Z(3) <= 6 | 7 | 0 |
| 4 | not needed | 12 <= U(4) <= 13 | 1 |
| 5 | not needed | U(5) <= 8 | 0 |
| 6 | 5 | 18 | 1 |
| 7 | not needed | 14 | 1 |

These are direct consequences of the actual equations, not a search over independent carry words. In particular, U(5)<=8 follows from E(5)=0, F(5)=1 and (U(5)+F(5))/10=E(5).

The actual upper-cut equation (V(k)+G(k))/10=F(k) gives G(0)=G(1)=1 and G(2)=0. The first three emitted eighth coefficients are V(1)=V(2)=V(3)=9.

## The genuine growing boundary at row 3

At row 3, the actual whole carry is 1, V(3)=9, and the actual low carry at column 8 is 0. The existing growing-boundary theorem therefore applies at k=7:

G(3)=1 implies that the next row's reflected cut at (W(3)+1)-8 is 0.

The source explicitly proves W(4)=W(3)+1 from the actual width-successor equation and the actual growing carry. It also rewrites nextColumns(R(3),W(3)) to R(4) through the supplied symbolic next-row equality. Thus the conclusion is exactly

G(3)=1 -> G(4)=0.

No fixed-width identification is made.

## Exact eighth-column recurrence

The following identities are returned by the public endpoint:

- V(4) = 16 + G(3);
- V(5) = 13 + 2*G(3) + G(4);
- V(6) = 6 + 4*G(3) + 2*G(4) + G(5);
- V(7) = (V(6)+1)%10 + 8 + (V(6)+G(6))/10;
- V(8) = (V(7)+1)%10 + (V(7)+G(7))%10.

The row-3 boundary condition and actual bit bounds imply 6 <= V(6) <= 11. The row-6 growing formula uses U(6)=18, its exact residue 8+F(6), and the SAME equation F(6)=(V(6)+G(6))/10. It does not replace F(6) by an unrelated witness.

## Terminal deductions

Row 8 is nongrowing. Its actual eighth-column formula is

V(9) = (V(8)+lowCarry(8,7))%10 + (V(8)+G(8))%10.

Both carries are at most 1, V(8)<=18 follows from admissibility, and V(9)<=9 is the original terminal hypothesis. If V(8)>=15, both summands have quotient 1 and their sum is at least 10. Therefore V(8)<=14.

If V(6)=8, the exact next formulas give V(7)=17 and V(8)=15+G(7), contradicting this bound. If V(6)=9 and G(6)=0, they give V(7)=8 and V(8)=17+G(7), again a contradiction.

Consequently the returned support is

V(6) in {6,7,9,10,11},

with the correlated implication V(6)=9 -> G(6)=1.

There is also a useful joint-cut consequence: G(4)=1 forces G(3)=0 by the row-3 port. The exact linear formula then becomes V(6)=8+G(5). Since value 8 is excluded, G(5)=1 and V(6)=9, hence G(6)=1. The public result retains G(4)=1 -> G(5)=1 and G(6)=1.

## Proof organization and validation boundary

Five private helper bodies are copied exactly from the immutable ForwardSeventh source. Fifteen small new helpers isolate arithmetic and width facts. A private seventeen-argument core works with opaque row and width functions, actual successor equalities, and actual carry equations. It contains no iterPairs expression and no omega invocation. The public wrapper contains no omega invocation and supplies every private hypothesis from the original history and the existing public providers.

The full public source type and imported example are byte-for-byte equal: 1413 UTF-8 bytes with the original framing, or 1407 bytes after trimming. The original caller block is exactly 648 UTF-8 bytes including its leading newline. Both paired file readbacks match their Git blob and SHA256 identities. Author static checks are recorded separately from independent review.

No native compilation, same-object replay, axiom audit execution, ordinary-seed enumeration, carry-state census, original payload request, or workflow activation was performed. The new source and imported audit remain native pending.
