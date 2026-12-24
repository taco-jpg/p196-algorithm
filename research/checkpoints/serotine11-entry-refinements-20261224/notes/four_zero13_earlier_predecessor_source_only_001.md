# Earlier supplied-word predecessor of the zero13 history

Status: source only. The three Lean proof terms are complete drafts. No Lean elaboration, kernel replay, or imported endpoint audit has run for this module. The draft is outside the sealed native005, native006, and native007 plans.

## Mathematical statements

Let q be the SAME complete admissible symmetric coefficient word of width L, with L at least 4. All carries below are the original recursively computed carry q.

For a nongrowth step, the complete successor begins (9,9,10,9) if and only if carry q (L-4)=0 and its source begins one of

- (4,9,15,4);
- (4,9,15,9);
- (4,14,14,14).

The third case is retained explicitly. The source prefix alone is not substituted for the actual inward-carry condition.

For a growth step, the same successor prefix is equivalent to source prefix (18,0,9,9) together with carry q (L-4)=1.

These equivalences concern complete supplied admissible words with their specified terminal carry. They do not assert that any displayed prefix occurs on the actual196 orbit.

## Exact carry calculation

Write c_i=carry q i and b_i=carry q (L-i). These are abbreviations for ports of a single physical carry sequence. The accepted source APIs supply

c_(i+1) = floor((q_i+c_i)/10),
b_i = floor((q_i+b_(i+1))/10),

and every displayed carry is at most one. The source coefficients are at most eighteen. No independently selected carry witness is introduced.

For nongrowth, the existing subtraction-free emission formula is

y_i + 10(c_(i+1)+b_i) = 2q_i+c_i+b_(i+1).

At i=0, c_0=b_0=0 and y_0=9 force q_0=4, c_1=0, and b_1=1. The second column then gives exactly two possibilities:

- q_1=9, c_2=0, b_2=1;
- q_1=14, c_2=1, b_2=1.

The third and fourth equations give the following complete cases.

| Source prefix | (c_1,c_2,c_3,c_4) | (b_1,b_2,b_3,b_4) |
| --- | --- | --- |
| (4,9,15,4) | (0,0,1,0) | (1,1,0,0) |
| (4,9,15,9) | (0,0,1,1) | (1,1,0,0) |
| (4,14,14,14) | (0,1,1,1) | (1,1,1,0) |

Thus the inward carry is zero in all three cases. Conversely, substituting each source prefix and that same inward carry into the accepted low and reflected carry recurrences fixes all displayed ports and gives the target four coefficients. The Lean proof records this converse, not merely the necessary tuple list.

For growth, the accepted formulas are

y_0 + 10c_1 = q_0+1,

y_i + 10(c_(i+1)+b_(i-1)) = q_i+q_(i-1)+c_i+b_i, for 0<i<L.

The terminal carry is b_0=1. The outer equation and actual reflected carry recurrence force q_0=18 and c_1=1. At the next column the prospective q_1=9 branch is inconsistent with the third column and its actual low carry. The remaining branch has q_1=0. The third and fourth columns force

(q_0,q_1,q_2,q_3)=(18,0,9,9),
(c_1,c_2,c_3,c_4)=(1,0,0,0),
(b_1,b_2,b_3,b_4)=(0,1,1,1).

Conversely these recurrences and the same b_4=1 recover the target prefix. Width four is permitted in the statement: any overlap or parity inconsistency remains inside the supplied Admissible assumptions. No disjointness assumption is silently added.

## Same actual history

The actual consumer starts with the accepted FourZero13DoubleGrowth theorem on the supplied d,e,g,t,L,W and its explicit e_1=e_3=0 hypotheses. It obtains h,U once. It then applies the accepted

Direct196Overflow.ZeroGapASecondActual.previous_columns (t-5) U h

to that exact canonical h. This supplies p,V at ordinary clock (t-5)-1=t-6, its width update, and its entire emitted-column equality to h.

The existing numeric196_width_bounds and canonical uniqueness supply V at least 4. The proof transports the four coefficients of that same h back to nextColumns (columnSum p V) V, then applies the two generic equivalences according to the actual terminal carry of p.

The conclusion retains:

- Canonical h at t-5 and Canonical p at t-6;
- U+1=W and W+1=L;
- nextWidth (columnSum p V) V=U;
- every column of p→h, h→g, and g→e;
- the full h prefix (9,9,10,9);
- V=U in the nongrowth alternative and V+1=U in the growth alternative;
- the exact corresponding source prefix and inward carry of p.

The theorem has no added reachability premise and makes no branch exclusion or P196 verdict.

## Reused accepted APIs and provenance

- Foundation: P196.Foundations.LychrelDigitSums, source SHA256 ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57. The proof reuses carry_bounded, folded_carry_transition, next_column_no_overflow, next_column_overflow_outer, and next_column_overflow_interior.
- FourZero13DoubleGrowth: exact source a2bd8b3a998938736b19267f0dfb50f1b9573976355cd9f82572b6c794bbf145 and accepted object 3af80736e2b04bf8f4d93d4847a896bb2ec48d433c1062ac59f0a66be7a62f18 from actual run51662721544.
- FourEntryPrevious: exact source e54474dbee98b018391c0ff02dadff5ec6a147f081a2a0b5292cde0ddc4fd18e, read from target-sources/P196/Direct196Nongrowth/FourEntryPrevious.lean.txt in accepted002 original ZIP bbbc265b3ead3432129acda802f797d858e53bf2e35c1a6bfe55d1e23f270ba1. Its accepted previous_columns call provides the exact interface reused here; no original object is rebuilt.
- GlobalFrontier: exact source 38f5b19db4e5389a63420efbf47f20a59db02ab1aab909b35c86de5aae954933 at immutable commit aac9239b7408b7cf26e9f2349c2da48ac94bc526.
- PaperLowCenters.width_add_carry and SevenColumnKernel.PalindromeBridge.canonical_unique are consumed through the existing accepted import closure.

## Pending verification obligations

The source remains uncompiled. Its constant-divisor omega obligations, elaboration of the three endpoint types, unchanged dependency bindings, SAME-object kernel replay, and imported three-endpoint axiom audit remain to be checked in a separately authorized future native gate. This checkpoint records no successful native stage.
