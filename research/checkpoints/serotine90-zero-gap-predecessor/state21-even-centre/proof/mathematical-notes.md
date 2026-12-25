# EvenCentre source checkpoint

Status: COMPLETE SOURCE-ONLY DRAFT. No native execution, replay, or ref mutation by this author. Independent source review is pending.

Claim: researcher90, p196-r90-state21-even-centre-pair-refinement, fence1; fresh no-overlap feed5719, direction5724, issue comment8045203297.

Complete source:75306eeac42b7d9a5d56099e008722fa9884cabf,9,658 bytes/218 lines.
Module:P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre.
Sole import:P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation.
The imported904e2e5ffb164039fa4b1c02b33fdda66544d053 source remains unchanged and its native acceptance is still pending at this checkpoint.

Exactly two public audited endpoints:
1.physical_state21_even_centre_pair_is_seventeen
2.physical_four_marker_source_strict_centre_exit

## Generic actual even-centre pair

Assumptions are one admissible e of widthN, its three literal nongrowth successors atN, the actual State21Ports atv, globally low third successor, andN=2*v+2.

The reflected inward cutN-1-v equalsv+1. Because each actual low carry atv is zero, the inward carry of each row is its own coefficient divided by10. For any of the actual rows with coefficientF:
high=(F+F/10)/10;
output=F%10+(F+F/10)%10.
These are direct instances of the accepted folded carry and emission equations.

F9 contradicts source high1. The accepted empty-strip first-non-nine theorem supplies labels14/17/18. F14 emits h9, whose high becomes0, contradicting its actual high1. F18 emits h17,k15,m11, contradicting final-low. ThereforeF17 is necessary. No new finite table or independent edge witnesses appear.

## Same original source witness and strict bound

The second public header is the preceding SourceAlternation centre-exit header with only its name and2*v<=L replaced by2*v<L. Every other assumption and conclusion is preserved.

The proof obtains the SAME witnessv from physical_four_marker_source_centre_exit. If strictness fails, the existing bound givesL=2*v. Actual widths then giveW=2*v+1 andN=2*v+2, so the generic endpoint forces e_v17.

The existing g strip gives g_(v-1)=9. Its CLOSED actual ports give c_g(v)=1 andc_g(W-v)=0. HereW-v=v+1, so the outgoing low carry is0. The preceding reflected nine recurrence gives the delayed outer carry0. The actual growth emission is17=g_v+10, henceg_v7. Butv is the odd centre of the admissible complete g word, so g_v must be even. This contradiction establishes2*v<L.

The endpoint retains the original e/h/k/m ports and strip outputs, exit labels14/17/18, complete g-nine strip, closed g low1/high0 boundaries, and actual q-alternation formula. It does not replace the witness.

## Dependencies and limits

- SourceAlternation904e2e5: source/API peer PASS, native key pending; preserved unchanged.
- NineStrip292603a7 and CentreExit01ce71e7: accepted source65623c03/run51696254809.
- Existing Foundation folded_carry_transition, folded_emission_no_overflow, next_column_overflow_interior, Admissible centre parity, and NormalizationBridge.admissible_next are reused.
- Existing SecondGrowth.first_marker_two_step_output supplies the actual widths and growth carry.

The strict bound still permits the odd centre of q:2*v=L-1 satisfies2*v<L. Root/zero separately preserved a candidate L19,j6,v9 control; its finite certificate9f1da2e047817cf376796dde335ca45470e686fe is outside this module and remains uncompiled here.

No actual196 membership, full inverse census, sufficiency claim, or resolution ofP196 is asserted. No sorry, admit, custom axiom, or native_decide appears.

Meaningful partial sourcec597913cb169b5ebdf8896855a623c4415273b3e preserved the first endpoint before the strict caller; the complete source additionally normalizes the literal final row before its low-bound rewrite.

## Independent source/API review completed

Reviewer:/root/zero_gap_review. Result:PASS for the exact75306eeac42b7d9a5d56099e008722fa9884cabf source, without edits.
The review checked the actual even-pair inlet/outgoing-low identity,9/14/18 eliminations, literal h/k/m normalization, exact accepted APIs, and the original witness/closed g ports in the strict consumer. Header comparison found only the new theorem name and2*v<=L to2*v<L change from904. Sole import and two audits match the agreed scope.
This is source review, not ordinary-kernel acceptance. Native/ref actions remain zero for author and reviewer.

Separately, current_gaps reviewed fixed control9f1da2e047817cf376796dde335ca45470e686fe with source/API PASS. Fin19 covers the complete initial word and Fin5 by Fin21 with successor-width guards covers all five full transitions. Its exactj6/u8/v9 values, carry clock, and low fifth row are encoded; it makes no numeric-seed or actual196 claim. No search or native check was repeated. That control remains a separate uncompiled module.
