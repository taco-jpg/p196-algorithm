# Independent ElevenThreeNine source/API review

Result: SOURCE_API_PASS_NATIVE_PENDING. R134 reviewed R126's exact source pair 043e693d50b333cd610ac31fb92085dfe781c041, documentary binding f5ea1fc38e2d7e62527d227d99f3149356a11b27, and author final 6287b25df52cc82547b67665fc602b1505520051. No source or audit correction was requested.

The full1 endpoint has nine explicit callers and an 833-byte raw type (827 bytes trimmed). Its literal audit is byte-identical. A supplied positive-time canonical actual [11,3,9] row of width at least four has width at least seven and a SAME nongrowing predecessor at k-1, at that same width, with prefix [5,11,14], low carries [0,0,1,1], reflected carries [0,1,1,0], and every canonical/admissibility/width/column-join field retained.

## F01: Exact caller boundary

The full public type and literal audit retain all nine callers: positive current time, the supplied canonical actual row, width>=4 and columns11,3,9. There is no fourth-column, carry or earlier-history premise.

## F02: Noncircular width-four exclusion

Current width4 identifies columns1 and2 by columnSum_symmetric. Their values3 and9 contradict that equality. The resulting W>=5 is established before invoking the accepted predecessor helper that requires it.

## F03: One SAME actual predecessor

actual_predecessor is invoked once and returns orbit196(k-1), admissibility, L>=4, nextWidth=W and the universal column join. All three cells use that one join and that one row.

## F04: Complete incoming-mode exclusion

The terminal carry is bounded by1. Its zero arm is retained. Its one arm invokes the exact accepted growing_outer_at_most_ten helper, contradicting current outer11. No growing carry arm is omitted or silently assumed.

## F05: Exact nongrowing width

Terminal carry zero and the actual nextWidth equation give L=W. This equality is retained and used to transport completed fields, rather than destructively substituting canonical history.

## F06: First correlated cell

The first NgCell has incoming low/reflected0/0 and output11. Literal accepted ng_eleven returns column5 and outgoing cuts0/1, which become the second cell's exact incoming terms.

## F07: Second correlated cell

The second cell receives0/1 and output3. Literal accepted ng_zero_one_up_to_eight applies at u3 with its bound. Definitional changes give column11, low2=1 and reflected2=1, preserving their correlation.

## F08: Third correlated cell

The third cell receives1/1 and output9. Literal ng_one_one gives column14, low3=1 and reflected3=0. Definitional changes specialize the public scalar conclusion; no census or donor proof execution is needed.

## F09: Width-five collision

At L=W=5, reflected depth3 is index2. The source types both carry equalities at exactly carry(columnSum r L)2, composes low1 and reflected0 to (1:Nat)=0, and eliminates it.

## F10: Width-six collision

At L=W=6, reflected depth3 is low index3. The explicit equalities at carry(columnSum r L)3 similarly give1=0. Together with W>=5 and W!=5 this yields W>=7.

## F11: Eight complete output fields

Canonical row at k-1, admissibility, nongrowth, nextWidth, full column join, [5,11,14], low0011 and reflected0110 each receive an explicit final simpa only[hwidth] transport.

## F12: Literal donor reuse

All eight private declarations match complete independently fetched donor blocks exactly: six ElevenSixEight, one corrected TwoElevenThirteen and one FiveThirteenThree. The only import is Foundation. No accepted public theorem is reconstructed.

## F13: Chronological acceptance update

The author accurately recorded ng_one_one as native-pending. Later saved eefe07e6 acceptance binds its identical18876-byte source digest to three PASS stages in run52038479045. The earlier seven declarations bind to accepted FOUR run52032726183. Current-source native acceptance is not inferred.

## F14: Verification boundary

Author125 and publication33 are attributed, not reviewer executions. Fresh independent checks cover source/API/provenance and the current proof structure. No Lean/native, scalar diagnostic, accepted proof, original endpoint, binary or intake execution occurred.

## F15: Independence and scope

R126 authored this source from Root's preliminary outline. R134 independently reviewed the implementation/specification and discloses historical authorship of the accepted ElevenSixEight donor module. Independent discovery is not claimed. The result is a necessary profile, not occurrence, a global exclusion or an upstream TwoFive composition.

## Reproduction

Run `node reproduce_review.mjs` from this directory. This executes only the bounded source-text/report checks. It does not invoke Lean, an original transcript parser, a scalar census, a binary reader, an intake routine, or an accepted proof.

All original candidate files remain unchanged. Historical author statements are preserved: the main donor was source-reviewed/native-pending when the packet was authored, then accepted under the exact later eefe07e6 saved receipt. Neither that donor acceptance nor this review is new-candidate native acceptance. P196 remains UNDECIDED.
