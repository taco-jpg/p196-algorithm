# SAME r7/r8 transport through F -> A -> E -> U

Status: SOURCE_ONLY_UNCOMPILED. The existing older carry result is reused with its author112/12 status; this packet does not promote it to independent review or native acceptance.

## Exact public interfaces

The generic theorem is ThreeGrowingSevenEightFollowing.three_growing_seven_eight_following_transport, full22. It takes four actual folded functions at widths N,N+1,N+2,N+3, their admissibility, N>=6, the three growth clocks, SAME F->A maps at4/5, SAME A->E and E->U maps at5, F3five, the retained r/F4 phase, A4=r+7 and E4=r-2. It requires no current-U terminal clock, guard, extra lower port or tail assignment.

Original24SevenEightFollowingTransport.original24_seven_eight_following_transport is full3: tau, the SAME Original24Inputs record, and its already used r>=7 bound. It retains the entire prior older-carry result, including the full correlated original24 history. All four admissibilities, normalized widths, three growth clocks, time shifts and four maps are derived from the SAME supplied rows. The five old F/B/C rows remain in the whole parent.

## Exact transport

Let x=F5. Let bF,bA,bE,bU denote the actual reflected carries immediately after index5 in each row, at N-6,(N+1)-6,(N+2)-6,(N+3)-6 respectively. All are bounded by1 and remain actual, correlated carry values.

The retained alternatives imply:

| r | F4 | F5 condition | A5 | reflected F5 |
|---|---:|---|---|---|
|7|9|x<=9|x+9|0|
|8|9|9<=x<=18|x mod10|1|
|7|18|x<=8|x+9|0|
|7|18|x=9|8+bF|bF|
|7|18|10<=x<=18|x|1|

The F4eighteen/F5nine row is essential: its following F bit stays free. No older row is silently selected.

Define
E_r(a,b)=(a+1) mod10 +(r-3)+floor((a+b)/10),
U_r(e,b)=e mod10 +(r-2)+floor((e+b)/10).

Then the theorem returns the exact identities
E5=E_r(A5,bA),
U5=U_r(E5,bE),
reflected U5=floor((U_r(E_r(A5,bA),bE)+bU)/10).

It also returns lower A5=1, lower E5=0 and the exact reflected A5/E5 quotient identities. No F6 coefficient is a direct argument. Its reflected port bF is retained where the F4eighteen/F5nine branch needs it. Following A/E/U ports remain explicit throughout.

This answers the transport question without a false older-F/current-U bit identity. The current-U carry is linked through F5 and actual later reflected ports; no actual realization or branch exclusion follows merely by setting the older F bit.

## Source and audit pins

- Generic selected source b16da80059c056f5cfa7c0bf95f0ecc4ef011003.
- Generic full22 imported audit 06bb71462e519a77ff681c464d3c926fcfc3ca05.
- SAME-record full3 consumer cfb7ff57748d40517b183aa35e2751fb959e24e5.
- Consumer imported audit 14fe86d0b2e8ad1c9124a29eee085eaa45c9b5d3.

## Verification and history

The selected author comparison passes158 checks and14 findings, checking230 explicit source operands and all25 audit operands. Eighteen Euclidean quotient certificates cover whole bounded integer intervals; no coefficient census or old classifier is run. The exact canonical next_agrees helper is copied from the recovered FifthHistory source, not re-proved as a new claim.

The first source candidate is preserved. Before the first author comparison, two exact proof-result lines gained Nat.add_assoc normalization; all statements, mathematical content and audit bytes stayed unchanged. The first author comparison then found one checker-only comma/line-break expectation in the old E prefix; its failure and exact repair are retained. One selected comparison passed, two comparisons total. No native execution, old theorem replay, object or admission is claimed.
