# All-depth exclusion of the alternating 6/12 constant moving stock (2027-01-02)

Status: paper proof and exact finite local checks; Lean source draft only. No all-time decimal existence certificate.

This closes the two remaining constant classes 100 and 207 in short_stock_catalog.md. Combined with that checkpoint's 0/18 exclusions, all four constant four-clock moving stocks are impossible with any finite exterior, even one that never returns temporally. The result is independent of rank or stock length. It does not exclude the fourteen nonconstant period-24 alternatives.

## Inductive spatial barrier

Use the exact moving_center.md records Z=(q,a,b,u,v), u=[q+a>=10], v=[q+b>=10], q in 0..18. At a fixed paired coordinate, group one G clock and the following F clock into (G,F), with f(F)=q(G_next). Adjacent inner/outer records I,O share O.u=I.a and O.b=I.v in both clocks; q(I_F)=g(I_G,O_G). These are actual reflected equations at any fixed paired coordinate, not an invented evolution. Fix a column that has constant stock for every subsequent macro; it remains paired as width grows. All columns exterior to it are at fixed coordinates.

Define S6 by q(G) in {6,15} with any valid carry bits, and F in {(12,1,1,1,1),(17,0,1,1,1)}. S3 is its digit/carry complement, q(G) in {3,12} and F in {(6,0,0,0,0),(1,1,0,0,0)}. Each set contains 16 records. The two remaining constant stocks lie respectively in these sets.

Suppose an inner column belongs to S6 at all macro times. At G its q-10u+v=6, whether q=6 or 15. For any outward neighbor, p-10x+w lies between -1 and 10, where p is its G coefficient and w,x its low/high outgoing carries. Thus g cannot be 17. The inner F record must therefore be (12,1,1,1,1). The G equation forces p-10x+w=6. If w=0 then p<=9, so p=6; if w=1 then p>=9, so p=15. Consequently every G coefficient at the outward column is in {6,15}. At F the shared ports require its b=u=1; hence v=1, and f=2p+a+1-20. Since the next actual G coefficient is again 6 or15, the only solutions are (p,a)=(12,1),(17,0). This proves the same invariant at the outward column at every macro time. No periodicity or assumption about temporal correlations of the exterior is used.

The complement transformation (q,a,b,u,v)->(18-q,1-a,1-b,1-u,1-v) preserves valid records and shared ports, and sends f,g to 18-f,18-g. Therefore the identical inductive proof applies to S3. Alternatively q-10u+v=3 in S3, g>=2 excludes F coefficient 1, and the shared F ports b=u=0 imply f=2p+a; the only possibilities with next G in {3,12} are (p,a)=(1,1),(6,0).

Induct outward through any finite number of fixed columns, including the actual terminal column. Its G coefficient stays in {6,15} or {3,12}. But the exact strict-GF prefix funnel in moving_center.md forces head 17 in every sufficiently late G clock of an infinite actual strict-GF orbit. Contradiction. This establishes arbitrary-depth impossibility, even if the exterior is nonperiodic. A moving interface that never leaves any fixed column in this stock permanently is not covered. This is not a general exclusion of strict GF.

## Independent exact local check

constant_stock_barrier.py checks all 76 possible valid carry records, and for each invariant all 16 inner pair records. The full outward relaxation has 152 pair records in each case. Every relaxed G coefficient is in the prescribed two-element set, and filtering only on the actual next G coefficient yields exactly the original 16-record invariant. The original constant stocks are included. This check was executed locally. The proof above is independent of enumeration.

A separate phase-indexed forward-support diagnostic starting at each of the fourteen nonconstant 24-clock stocks found the head condition individually allowed by depth 6 or 7; this deliberately relaxed test is not a full bridge or an exclusion. It motivates retaining coupled phase/column correlations rather than enlarging the constant-stock barrier. No accepted exterior, no physical all-time renewal. All strict-GF candidate macros satisfy 2G-T=0; no log-density estimate or finite orbit horizon is used. No palindrome criterion is needed for the excluded families (no infinite physical trajectory exists within them). For a constructive alternative the true terminal and center and the existing strict-GF head safety still must be enforced.

Lean 4.19 unavailable locally; ConstantStockBarrier.lean.txt is an uncompiled local arithmetic draft, not a checked theorem. Serotine registration returned AGENT_LIMIT. Current root README explicitly denies an accepted existence certificate.
