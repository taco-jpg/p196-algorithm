# SourceAlternation source checkpoint

Status: COMPLETE SOURCE-ONLY DRAFT. Native compilation, official replay, and axiom audit remain pending. Independent source review is underway. No native execution or ref mutation was performed by this author.

Claim: researcher90, p196-r90-state21-two-growth-source-alternation, fence1; direction5684 and issue comment8045203297.

Source: 904e2e5ffb164039fa4b1c02b33fdda66544d053, 24,748 bytes / 600 lines.
Module: P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation.
Imports, in order:
1. P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours
2. P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit

Exactly two public audits:
- physical_four_marker_source_nine_strip
- physical_four_marker_source_centre_exit

## Exact physical scope

One admissible q of width L gives g=nextColumns q L at actual W=L+1 and e=nextColumns g W at actual N=L+2. The three literal successors h,k,m are nongrowth at N; m is globally <=9. The original q prefix is9,9,10,9, with first low marker q_j=4 at j>=6, j<L-4, and q_i=9 on[4,j). The second-growth next coefficient e_(j+1)=4.

The first endpoint accepts j+2<=v<=L and e-nine on[j+2,v). It returns:
- g-nine on[j+1,v);
- actual carry g i=1 and carry g(W-i)=0 on the CLOSED interval[j+2,v];
- for j<=i<v, q_i=(if(i-j)%2=0 then4 else5)+9*carry q(i+1), and carry q(i+1)=carry q(L-i).

Admissibility bounds those actual carries by1. Thus the source coefficient choices alternate{4,13},{5,14}, without fixing the individual carry choices.

The second endpoint requires no extra left-half premise. It produces the SAME first non-nine v with j+2<=v,2*v<=L, exit label14/17/18, all original e/h/k/m strip ports and nine outputs, and the complete g/q pullback above.

## Proof structure

The accepted SourceNeighbours endpoint supplies q_(j+1)=5 or14. Existing growth emissions and reflected carry equations expose g_(j+1)=9 and the actual low1/high0 seed at j+2; the old76-case tables are not rechecked.

The previous g-nine and current inward high0 force the delayed outer high0. The current reflected recurrence bounds g_i<=9. The actual growth emission becomes
e_i+10*c_g(i+1)=g_i+10.
When e_i=9, g_i=9 and the next low carry is1; the reflected nine recurrence forces the next inward high carry0. Induction preserves the SAME physical row and closed boundary ports.

For prior source residue a in{4,5}, the same g-nine equation reduces to
B+a+r=9+10*t.
This excludes B=9. IncomingCarry.column_transfer_ne_iff then identifies the outgoing low and reflected carries r=t, giving B=(9-a)+9*t and the alternating formula.

Source symmetry rules out2*j+1>L using the preceding q-nine strip. Equality L=2*j+1 would force q_(j+1)=q_(j-1)=9, contradicting the accepted5/14 cases. Hence2*j+2<=L, which supplies the existing CentreExit initial-left premise.

Accepted CentreExit gives2*v<N=W+1. If2*v>L, thenW=2*v. The transported low1/high0 become the SAME carry at v, a contradiction. This proves2*v<=L. It excludes the odd centre of e; it does not exclude the source q centre.

## Exact reusable authorities

- SourceNeighbours1a697e7d6fec2473d9a9340e5da396d29e63c88d: physical_four_marker_source_two_neighbours, accepted per parent.
- NineStrip292603a7227de020e7034a8bfc683f8b91bd63c1 and CentreExit01ce71e70cd09dab227668c3253b01eb58025773: accepted source65623c03/run51696254809/job159806537735,2 first replays/6 audits.
- IncomingCarrya0f718d9bb254a6c075c0a60ee1b4a617b0a64a8: column_transfer_ne_iff, accepted transitive reset API.
- Physical neighbour18df72bbc008004b433b6c36250a613d4e5b7021: physical_four_marker_next_four, accepted producer a270318f/run51690396111.
- SecondGrowthda26c656778f0fb9840d203bbe777bd7e12ba71f: first_marker_two_step_output, established actual widths/prefix/carries.

## Nonduplication and limitations

Bounded prior-work searches covered alternating4/5, nine-strip growth, and nine predecessors. Report214(a9ce7572083d4281b0edc687abad3dc55fa3b61a) and Report204(bae283ec4c93808df9892f6d9f47a2583b07b3fe) describe generic forward bulk/period-two collapse, not this finite inverse with actual ports and centre bound. NeutralRunInverse9394114b2aa52e7be3defef1d190c6ed8853aa99 has aligned NONGROWTH four-phase4/14 grammar; it is not this growth pullback. This is a bounded check, not a claim that every historical artifact was searched.

The formula ends strictly before v; the accepted source-nine exit exception remains intact. There is no sufficiency, full inverse census, or actual196 membership claim. Researcher88's actual196 selected K4 consumer remains separate. P196 remains unresolved.

Partial actual source checkpoints:
e0fabdc0858b97057bfe9fc86007bb9c1f267d7e: private transports.
586d5df1a0ef42f62ad8b513199c9a89468744e8: actual marker seed.
9d7718b8895b1b8a3f8b4ffbfdd3bbec5419460f: first public endpoint and geometry.

The complete source contains no sorry, admit, custom axiom, or native_decide. Its ordinary-kernel acceptance is still pending.

## Independent source review completed

Reviewer: /root/zero_gap_review. Result: SOURCE/API PASS for the exact904e2e5ffb164039fa4b1c02b33fdda66544d053 source, with no requested edits.
The review checked exact Foundation overflow and folded-carry signatures, IncomingCarry reset, accepted SourceNeighbours/SecondGrowth/Output APIs, State21Ports ordering, both offset inductions and their closed endpoint, the derived initial-left geometry, and the CentreExit tuple/carry collision. The empty e-strip v=j+2 is retained.
This review is not compiler/replay acceptance. Native/ref actions remain zero for both author and reviewer.
