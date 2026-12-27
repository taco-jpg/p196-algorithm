# ThirteenSixteenZero — independent implementation and full API review

Status: SOURCE_API_PASS_NATIVE_PENDING. No source or audit change is requested. The current candidate is the unchanged d7dc1b6b24816915644d7b72f2d4b49aa811e63a pair, with corrected provenance at 818daab0262d676d4a97dc5a94cc0bb017c6e7a2 and author final 84b75558dec5bbb7d13571292b9ee0efa2a6af06.

The public endpoint has nine explicit callers, a literal raw209-byte type and trimmed203-byte type. Its imported audit opens DecimalDigits, FoldedDecimal and Lychrel196 explicitly. The review's 173 static source/API/provenance checks and 56 report-contract checks pass; the 15 substantive findings below are separate mathematical inspection.

## F01: Exact actual-prefix specification

The public theorem has exactly nine explicit callers: k, W, d, hk, hcanon, hW, h0, h1, h2. It excludes the actual positive-time canonical prefix [13,16,0] at supplied width at least four, with no fourth-column, current-carry, extra-history or occurrence premise.

## F02: Width four excluded before predecessor selection

At W=4, columnSum_symmetric at index1 identifies current columns1 and2. The supplied values16 and0 contradict that equality. Thus W>=5 is established before actual_predecessor is called; the helper's width premise is not assumed circularly.

## F03: One canonical predecessor and complete join

The wrapper obtains one predecessor row r for orbit196(k-1), admissibility, L>=4, its width relation and complete next-column join. All three local output equations are projections of that same hcols relation. Ignored certificates have explicit underscore binders.

## F04: Both terminal carry cases covered

The local obstruction splits carry p L=0. In its complement, admissibility's carry bound forces carry p L=1. The literal accepted growing_outer_at_most_ten consequence contradicts current first output13. No growing case is dropped.

## F05: First nongrowing cell

The accepted NgCell x 0 0 13 helper fixes x=6, next low carry0 and reflected carry1. The source applies it to p0 with the actual initial and terminal carries.

## F06: Genuinely new second-cell implication

For NgCell x 0 1 16, the reflected quotient requires x+b>=10. A zero low quotient would leave only x=9,b=1, inconsistent with output16. Hence the low quotient is1; the emission36=2x+b fixes x=18,b=0. This verifies the new scalar implication without executing its saved diagnostic.

## F07: Accepted third-zero contradiction

The outgoing low1/reflected0 from the second cell are exactly the input cuts of ng_1_0_zero_impossible. Its complete156-byte declaration is identical to accepted ThirteenSevenOneZeroObstruction, including the x9 wrap contradiction. Reuse is authenticated independently.

## F08: Local index guards

The local theorem's L>=3 makes all three indices0,1,2 valid. Its carry bounds and NgCell bounds come from the same Admissible L p. The actual wrapper supplies the stronger L>=4.

## F09: Literal full API audit

The imported audit repeats the raw209-byte public type, trimmed203, and applies the fully qualified endpoint to all nine callers in order. Both files print axioms for actual196_thirteen_sixteen_zero_prefix_impossible. The literal audit explicitly opens DecimalDigits, FoldedDecimal and Lychrel196, so its unqualified names have the intended importer scope. Static scope inspection is not a Lean parsing claim.

## F10: Foundation-only closure

The candidate imports only P196.Foundations.LychrelDigitSums. Its seven exact private donors do not introduce imported object dependencies. Strict options remain; no sorry, axiom declaration, native_decide or linter relaxation appears.

## F11: Actual audit path

The paired tree and exact two-addition delta establish sources/ImportedAudit.lean.txt. The initial handoff's audits/ThirteenSixteenZeroIncomingObstruction.FullTypeAudit.lean.txt returned404. This is a handoff-path qualification, with no candidate-byte change.

## F12: Retrospective donor classification

Root discovered that the target-zero scalar was already accepted, then the reviewer authenticated the complete donor source, exact declaration and saved selected three-stage acceptance. The candidate has seven accepted private declarations, one genuinely new scalar lemma and two new composition declarations. The earlier six-donor/two-new-scalar description is retained as historical.

## F13: Closed diagnostic custody

The once-only saved152-assignment diagnostic contains76 assignments for new target16 and76 for the already accepted target-zero cell. The latter repetition occurred before the donor was identified. It remains recorded honestly; neither the author correction nor this review reruns either cell.

## F14: Accepted module versus partial cohort

The U9 receipt is a full successful cohort; the older Thirteen receipt is a valid partial cohort. The selected ThirteenEighteen and ThirteenSevenOneZero modules each have complete compile/replay/audit PASS receipts and exact source digests. No unrelated historical cohort outcome is promoted.

## F15: Review and native limits

Root authored this candidate. The reviewer independently inspects the implementation, type, donor identities and saved evidence without claiming independent discovery. No Lean/native execution, accepted-proof replay, diagnostic, original endpoint, binary read, intake or ref action occurs. Candidate native acceptance remains pending and P196 remains UNDECIDED.

## Provenance and evidence

Seven private declarations are exact accepted source reuse. The genuinely new scalar is ng_0_1_sixteen. Root's original author packet misclassified the accepted ng_1_0_zero_impossible as new; the corrected packet preserves that history. The saved once-only diagnostic contains76 assignments for target16 and76 for the previously accepted target-zero cell. The reviewer authenticates the existing result without executing either diagnostic.

The complete three donor sources and two saved original result files are included in REVIEW_INPUTS.json. The older Thirteen receipt is a valid partial cohort; its two selected donor modules each have three PASS stage receipts. No original endpoint, binary object, protected archive, or runtime is accessed.

The actual audit path is sources/ImportedAudit.lean.txt. The initial handoff's alternative audit path returned404 and was corrected from the actual paired Git tree. Candidate bytes never changed.

## Reproduction and limits

Run node reproduce_review.mjs in this review directory to reproduce only static source and report checks from preserved text. It does not execute Lean, the scalar diagnostic, an accepted proof, a native checker, a reader, an inflater, or an intake routine.

The prior related ElevenThreeNine importer-scope review omission is disclosed in REVIEW_SCOPE_STRENGTHENING.json. The current candidate already contains the required namespace directive. Source/API approval is not Lean parsing or native acceptance. P196 remains UNDECIDED.
