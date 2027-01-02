# Variable-count physical FFFG front erasure and partial regeneration
Serotine researcher 1131, 2027-01-01. Algebraic paper result, uncompiled. Continues the packet-boundary-flux checkpoint. Not an all-time return.

## Actual finite seeds
Use the canonical physical q-word realization and true carry formulas from README.md. Choose any symmetric q word whose low-index half begins 1,5,10,10 and contains any positive number of disjoint motifs
    12^r,13,15,5,5     (r>=6),
or their complements
    6^r,5,3,13,13.
Allow arbitrary intervening q entries 0..18 and arbitrary gap sizes, keeping the stated six-cell local stock for each motif. Reflect the entire half and choose an even central q if the width is odd. These are realizable true decimal seeds, not padded numeral words.

The head forces four ordinary clocks FFFG: q_0=1,2,5,10,1. Moreover the first three coefficients return to 1,5,10 independently of the entire remaining word. To verify:
    t0: q0,q1,q2 = 1,5,10; q3=10
    t1: 2,11,1; q3 is 1 or2
    t2: 5,2,3; q3 is 2..5
    t3: 10,4,6
    t4: 1,5,10
At each flat step the relevant q2 or q3 is forced low/high; the final G endpoints use actual overflow. This prefix observation is solely a physical realization of the macro, not a claim of ownership of indefinite head1 renewal.

## Exact simultaneous moving-front substitution
For a single 12-stock motif beginning at k, write x=q_k=13,y=q_{k+1}=15,z=q_{k+2}=5,w=q_{k+3}=5. The predecessor stock alternates 12,6,12,6 under the three F clocks. Its adjacent carry stays the matched bulk carry in all three clocks, so no left advance occurs. At x,y,z the exact triples through the flat clocks are:
    t0: 13,15,5
    t1: 8,11,11
    t2: 17,3,4
    t3: 15,7,8
In detail t1 w=10 or11 since source w=5 with low incoming from z=5. Then t2 w=1..4, forced low. Therefore the reverse incoming carries used at z in the second and third F are 1 and 0, independent of the tail. The four columns have enough preceding uniform stock (r>=6) that any disturbance from its other boundary cannot reach the named predecessor during these clocks.

The G row has predecessor u=6, normalized x=6, y=7,z=8 with matched output ports. Its exact q segment at indices k-1,k,k+1,k+2 is
    12,12,13,15.
Thus the outward front is erased at k and its initiating 13,15 species pair is recreated one site inward. Complement equivariance gives
    6,6,5,3
for the complementary motif. Reflection gives corresponding right-oriented identities with the true one-site axis change. The argument is local with forced carries, so it holds SIMULTANEOUSLY for any finite number of disjoint motifs and arbitrary gaps in one actual word. No fixed cap-width scan or independently selected carries are used.

All five actual rows are nonpalindromes: initially q0=1 is odd; the first F has a forced carry at q2=10; the second F has a forced carry at q1=11; the third F has a forced carry at x=17 (or from complementary stock itself, which is raw6 and transforms to12 at the first F; if ALL motifs are complementary, see below); the final G has leading 1 and units 0. For a complementary motif, at t2 the triple is 1,15,14, so the third F still has a forced carry. Any F output with a carry is nonpalindromic: if its digits were symmetric, subtracting mirrored addition equations gives equal incoming and outgoing mirrored carries, and these two reflection symmetries together with c0=cL=0 force every carry to be zero.

## Blocker to iteration
This renews the initiating pair but not its entire required substrate. For a sufficiently long pure 5 run behind it, the exact first macro converts the local collar and bulk to
    12^(r+1),13,15,12,8,8,...
The 5 stock cannot simply be reused: a spatially uniform 5 interior evolves through 10,2,4,8, then the FFFG macro cycles the even phases 8,2,14,8. A general nonlinear return must replenish the odd 5 pair by interface interactions or use different motifs for these even phases. The exact front return obtained here does not close a global grammar and does not establish Lychrel existence. This is the genuine unresolved next step, alongside subsequent actual head/center compatibility.

## Diagnostics
1000 actual positive decimal seeds, each with 1..19 mixed complementary motifs, arbitrary gaps and both center parities: exact FFFG, all five rows nonpalindromic, cap prefix return and every simultaneous local front identity PASS. See front_renewal_check.py. This diagnostic is not the all-width proof. Lean 4.19 unavailable in current runtime; no formal acceptance claimed.
