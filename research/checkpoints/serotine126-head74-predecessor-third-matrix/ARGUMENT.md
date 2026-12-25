# Same-history predecessor thirds for head (7,4)

Status: SOURCE_ONLY_REVIEW_PENDING_NATIVE_PENDING. The exact source and full imported audit are published together at 6400047ab5ea81a713def913aa8b7d28cf911816. The result remains generic and deprioritized; no independent review, native result, object, or proof acceptance is asserted for this new module.

## Scope and exact rows

Let S=s, V=iterPairs s L 1, R=iterPairs s L 2, and Q=iterPairs s L 3. Every coefficient and cut below belongs to these same rows at their actual widths. The public complementary theorem assumes only Admissible L s, Q[0]=7, Q[1]=4, and Q[2]=17 or 18. The matrix theorem removes the third-coordinate premise by consuming the existing Head74 support theorem. Neither theorem assumes an initial width, a first-hit condition, a terminal row, or original196 orbit membership.

The existing Head74, Head312, and FourthIncoming interfaces supply widths L>=4, width(V)=L, width(R)=L+1>=5; heads (6,9), (12,18), (3,12), (7,4); and whole-row carries 0,1,0. Those source-reviewed providers remain native-pending. Their attempted cohort run51802804791 failed before Lean while fetching an existing review commit; it accepted no new proof.

Define the actual cuts:
- a = carry S (L-3);
- b = carry V (width(V)-3);
- c = carry V (width(V)-2);
- e = carry R (width(R)-3).

## Physical equations

The initial second-column emission is 18 = 9 + (9 + carry S (L-2)) % 10. The binary carry bound forces carry S (L-2)=0. The high third-column transition then gives (S[2]+a)/10=0. The low inlet is zero, so V[2]=S[2]%10+(S[2]+a)%10. Since S[2]+a<10, this equals 2*S[2]+a.

The growth edge has low inlet1, delayed previous coefficient18, and actual linked high cut c=(V[2]+b)/10. Therefore
R[2]=(V[2]+1)%10+(18+c)%10.
The next high transition gives (R[2]+e)/10=0, and the nongrowing emission gives
Q[2]=(R[2]+1)%10+(R[2]+e)%10.

These are direct specializations of folded_carry_transition, folded_delay_update, and the two folded emission APIs. No independent scalar choice replaces any cut.

## Complementary high-third inverse

Because c<=1, (18+c)%10=8+c, so R[2]>=8. The high quotient zero yields R[2]+e<10, hence R[2]<=9. If R[2]=9, the same quotient forces e=0 and the last emission gives Q[2]=9, contradicting the high-third premise. Thus R[2]=8. The last emission reduces to Q[2]=17+e; its two supplied alternatives give exactly (Q[2],e)=(17,0) or (18,1).

Substitute R[2]=8 and the actual equality c=(V[2]+b)/10 into the growth equation. If V[2]<9, both quotient and low modulo reduce and the right side is V[2]+9, impossible. If V[2]=9, b=1 gives output9, so b=0 and c=0. If V[2]>9, the bound V[2]<=18 and b<=1 force c=1; then the right side is at least9, again impossible. Consequently V[2]=9, b=c=0. The initial equation 9=2*S[2]+a with a<=1 forces S[2]=4 and a=1.

Only two new scalar helper proofs are needed. The initial second-cut helper and initial-third profile helper are exact byte copies from the existing Head749 source. The entire common physical-prefix derivation and its impossible-head branch are also copied byte-for-byte.

## Complete necessary matrix

The existing Head749 endpoint supplies the two Q[2]=9 alternatives. Combining that endpoint with the complementary result gives:

| S[2] | V[2] | R[2] | Q[2] | a | c | b | e |
|---|---|---|---|---|---|---|---|
| 0 | 0 | 9 | 9 | 0 | 0 | unspecified by this conclusion | 0 |
| 4 | 9 | 9 | 9 | 1 | 1 | 1 | 0 |
| 4 | 9 | 8 | 17 | 1 | 0 | 0 | 0 |
| 4 | 9 | 8 | 18 | 1 | 0 | 0 | 1 |

This is necessary support, not an assertion that every listed case has a complete admissible realization. The matrix's public composition uses no omega tactic.

## Duplication boundary and intended use

The already accepted OuterElevenNine010aThirdAlignment.six_step_third_alignment fixes initial third9 in the selected forward head sequence74/148/513/117/29/59/119 with clock010100. Its result is already used directly in the existing FourthPhysical source. Thus the present17/18 alternatives do not add an exclusion to that selected nine-edge lane. They describe generic head74 histories before a forward selection is supplied. No additional native theorem duplicating initial-third9 is proposed. The existing Head749 result remains the relevant predecessor restriction when that selected lane is known.

No fourth-coordinate consequence, first-hit branch selection, global196 nonreachability, or new runtime result is included. Publication and independent source review are required before any root-owned native consideration.
