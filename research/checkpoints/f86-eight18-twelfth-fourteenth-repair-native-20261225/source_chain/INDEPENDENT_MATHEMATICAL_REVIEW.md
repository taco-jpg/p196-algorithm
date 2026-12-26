# Independent FourteenthJoint source review

## Exact result and preserved scope

The candidate adds one conditional necessary support theorem for the existing U9 = 18 branch. The original seventeen explicit binders, fourteen premises and five branch implications are unchanged. The complete prior FourteenthExclusion conclusion is retained as the first conjunct. The new conjunct has precisely the existing trigger U10 = 9, Q9 = 5, Q10 = 9, carry Q (L - 10) = 0; it introduces no new theorem premise or external width assumption.

The new coordinate order is (U13, U14, T14, R14, Q14, carry U (L - 15), carry T (L - 15), carry R (L - 15), carry Q (L - 14)). The five literal rows are:

| U13 | U14 | T14 | R14 | Q14 | U cut15 | T cut15 | R cut15 | Q cut14 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|17|14|9|0|2|0|1|1|0|
|17|15|12|5|11|1|0|0|1|
|18|16|14|10|2|1|1|1|0|
|18|17|16|14|9|1|1|0|0|
|18|18|17|15|11|0|0|0|1|

These are necessary alternatives only. Neither the source nor this review establishes that an actual orbit reaches any surviving row. No original Tenth or ThirtyOne tuple is deleted by this endpoint.

## Same actual future rows

FutureB U L is exactly nextColumns (Q U L) L, of width L + 1. Its C and D rows are the actual two nongrowing successors at that same width. The copied canonical transport lemma uses the original U/T/R nongrowth, Q growth, all three later nongrowth premises and the terminal palindrome. It therefore supplies D14 <= 9 on the same future, rather than on an independently selected compatible row.

The retained Q11 = Q12 = 7 forces B12 = 14, hence low B13 = 1. Together with B13 = 9 this gives low B14 = 1. The retained B and C reflected cuts at (L + 1) - 14 are both zero. Thus, writing b = B14, c = C14, sb/sc for their next reflected cuts, the actual equations give b + sb <= 9, c + sc <= 9, c = (b + 1) % 10 + (b + sb) % 10 and D14 <= 9. The positive lower bound for b comes from the actual growing Q emission with Q13 = 2 or 11.

The scalar proof splits b = 9 and c = 9. These cases give respectively b = 9,c = 9 or b = 4,c = 9, with both next cuts zero. Otherwise both relevant C remainders are unreduced small values; D14 <= 9 forces b = 1 and c in {3,4}. The proof does not impose zero cuts in the b = 1 case.

## Exact raw support and carries

For the first retained Thirteenth state, (U13,T13,R13,Q13) = (17,15,11,2), the actual low carries at14 are (1,1,1,0), while the reflected U/T/R cuts at14 are (1,1,0). The actual Q reflected quotient and growing emission restrict Q14/cutQ14 to (2,0),(7,0),(11,1),(16,1). The isolated scalar proof gives exactly four raw U/T/R rows.

For the second state, (18,17,15,11), all four low carries at14 are one and the three reflected cuts at14 are one. Its Q possibilities are (2,0),(7,0),(9,0),(11,1),(16,1), giving exactly five raw rows. The source explicitly splits the three supplied actual U/T/R next cuts into zero or one, then uses ordinary bounded Nat arithmetic. This review compared those declared rows and their exact dispatch paths; it did not execute a finite assignment model.

## Same predecessor witness and internal width

The endpoint selects the accepted Eighteen predecessor witness once. It obtains canonical A at t - 2, canonical P at t - 1, W = V + 1, L = W + 1 and both pointwise growing joins A -> P -> U. All incoming lemmas receive these exact A/P/U functions and joins.

The original palindrome at t + 7 and the accepted no-palindrome-through100 result imply t >= 94. The accepted canonical width estimate and canonical-length equality then give L >= 27. This supplies every column through15 and every reflected index through16 in A, P, U and B without another public hypothesis.

The incoming prefix derives P10 = 9, P11 = 10, P12 = 9, low P13 = 1, carry P (W - 13) = 0 and A12 in {5,14}. The reflected equations use P's width W, the ancestor equations A's width V, the U/T/R/Q equations width L, and all B/C equations width L + 1.

## Three new contradictions and the inherited exclusion

1. U13 = 17, U14 = 15, Q14 = 7: the same incoming equations force P13 = 7, P14 = 8 and A14 in {6,15}, so P15 >= 5. The actual zero reflected U cut at15 and the incoming emission force U15 = 9. The three zero U/T/R cuts then give T15 = R15 = 9 and Q15 = 18, with the required low carries derived from the actual column14 values. Q14 = 7 gives B14 = 9; the future restriction forces its next reflected cut to zero. The growing Q emission makes B15 at least15, contradicting that zero quotient.

2. U13 = 18, U14 = 17, Q14 = 7: the incoming equations force P13 = 8, P14 = 9, the next P cut zero and P15 >= 5. The same emission therefore gives U15 >= 14. The actual zero T and R reflected quotients force T15 = R15 = 9 and Q15 = 9. The identical actual B zero-quotient contradiction follows.

3. U13 = 18, U14 = 18, Q14 = 16: the incoming equations force P14 = 9, the next P cut one and P15 <= 16, with U15 = P15 % 10. The actual one U reflected quotient and its bounded next bit force U15 = 9. Consequently the next U bit is one and T15 = 0, so R15 <= 2. This contradicts the actual one R reflected quotient at15.

The fourth raw-row deletion, U13 = 17 and U14 = 16, is exactly the previously source-reviewed FourteenthExclusion result. Every contradiction is explicitly eliminated with False.elim into the support goal. The five remaining rows match both the public predicate and its literal audit.

## Additional future conclusions

For the four surviving rows with Q14 != 9, the same Q growing emission gives B14 = 4, hence C14 = 9 and both next B/C reflected cuts zero. For Q14 = 9, it gives B14 = 1 and C14 in {3,4}. These conclusions do not substitute a different future witness.

## Source, audit and API inspection

All77 declarations were read or compared as exact copied spans against their authenticated full providers. The29 copied spans and three explicit ancestor adaptations have exact forward/inverse identities. The19 imported API headers match their complete retained primary source texts and actual UTF8 offsets. The new ancestor cases explicitly split the reflected quotient before arithmetic; the audit directly applies the fully quantified public endpoint without re-introducing binders. Its two original33/31 lists and all five new nine-coordinate rows are literal. No sorry, admit, new axiom, unsafe declaration or native_decide occurs.

This is a genuine independent source and provenance review, not Lean elaboration or native acceptance. All copied proof text is part of the new uncompiled module. The five dependency objects remain unadmitted in this frozen source packet. The later genuine d145 FourteenthExclusion source review is authenticated separately; its historical pending-review label in the candidate is preserved.
