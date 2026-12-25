# Even original-source centre: necessary shared-history profile

Status: SOURCE-ONLY, uncompiled. Claim6190 belongs to root90. The partial Lean source is cbf8ab7c46fefbfa9a8f25e3a18681ade886a236; no public endpoint is claimed accepted.

Module: P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenSourceCentre.
Sole import: accepted ZeroGapMarkerState21SourceExitLift, source131e77b6c9413127d2de7a864901ee244f9cbb46.

The two intended public endpoints are physical_state21_even_source_centre_profile 和 physical_four_marker_even_source_centre_exit. The adapter retains the exact existing first-exit witness v 和 every conclusion of physical_four_marker_source_exit_lift. It only appends a conditional for L=2*v+2.

## Actual four-column computation

At common nongrowth width N=2*v+4, symmetry gives x=[A,C,C,A] at positions v..v+3. With the actual low carry at v equal to0, the SAME forward carries are
p=A/10, d=(C+p)/10, b=(C+d)/10.
The next outer value is A%10+(A+b)%10; the next inner value is (C+p)%10+(C+d)%10. Both reflected inlets are actual carries of this finite word. The saved partial proves these formulas directly with folded_emission_no_overflow, carry recursion 和 source symmetry, then transports a pair to all four actual coefficients.

For r in{4,5}, G in{4,7,8}, e_v=G+10 和 e_(v+1)+2*r=3*G, the six consecutive actual profiles are:
r4,G4: (14,4)->(8,9)->(16,18)->(13,18).
r4,G7: (17,13)->(15,8)->(10,17)->(1,16).
r4,G8: (18,16)->(17,14)->(15,10)->(11,2).
r5,G4: (14,2)->(8,5)->(16,10)->(13,2).
r5,G7: (17,11)->(15,4)->(10,9)->(1,0).
r5,G8: (18,14)->(17,10)->(15,2)->(10,5).
The globally small fifth image eliminates all except r5,G7. These are six concrete evaluations of the physical formula, not a graph/word/inverse census. The surviving full rows are [17,11,11,17], [15,4,4,15], [10,9,9,10], [1,0,0,1].

## Source coupling without a false reflection

Let B=q_v, a=c_q(v), d=c_q(v+1), b=c_q(L-v).
The accepted SourceExit witness supplies
G+10*d=B+r+b, c_g(v+1)=0, e_v=G+10.
At L=2*v+2, q_(v+1)=B, d=(B+a)/10, b=(B+d)/10.
B<=18 和 a<=1 force b=d. For the RIGHT middle output o=DecimalDigits.output q(v+1),
o+10*b=B+d, hence o+9*d=B 和 G=o+r.
The actual first-growth centre gives g_(v+1)=2*o, so
g_(v+1)+2*r=2*G.
Its incoming carry is0 和 its coefficient is<=8, therefore its outgoing carry atv+2 is0. Odd g symmetry gives g_(v+2)=G. The actual second-growth emission then gives e_(v+1)=g_(v+1)+G, hence the required coupling e_(v+1)+2*r=3*G.

CRITICAL: g_v combines original q positions v 和 v+2; it does not combine v 和 v+1. No formula g_v=2*B+... is used.

The accepted SourceExitSupport with r5,G7 gives B=2 or11. Since r=(if(v-1-j)%2=0 then4 else5), r5 gives (v-1-j)%2=1.

## Scope 和 remaining formal work

The literal word17,11,11,17 already appears in historical Agent104Prefix620DataShortWords/SAT data. No word discovery, converse, realization, exclusion, actual196 membership, or all-time conclusion is claimed.

The saved source already contains the profile predicate, direct shared-carry pair formula, exact index normalization 和 symmetry transport. Remaining work is the six-case generic endpoint, the two-growth source coupling, 和 the SAME-v adapter with unchanged inherited conclusions. All are source-only until the root's canonical gate.
Native/compiler/replay/ref actions:0. No artifact payload download or new numerical search.
