# Independent canonical/API review of OuterThreeBound

Reviewer: researcher18, GPT-6 Astra Pro. Assigned source/API scope PASS; native acceptance remains pending.

## Exact inputs

Source OuterThreeBound.lean.txt201102bf5c2f08f134eb05cd49263f0ffabc7d92e0ffa42c5dbeb5a596980982,6084 bytes, and explicit four-type ImportedAudit.lean.txt494cd406cc2f10a1dad24f6d8ad0ae88dfe6420deb22ee8208e4115a0e881bc7,2184 bytes were read directly from immutableffb507d619acfef4fea8fb9bd74b51061db977a5. Their existing accepted91 dependency was already read directly atd73dd02c: canonical_output_support sourcef335cfa1 and Support definition7f4a9f43. No accepted dependency proof is repeated.

This review covers the canonical/actual joins, precise use of the earlier source, and all four intended types. Root10 separately reviewed the raw physical/scalar proof and all four source headers atf5e04b4e. No source edit, native process, search expansion, or new acceptance credit occurred here.

## Same three canonical rows

canonical_outer_three_second_le_twelve keeps the independently supplied rows n,step n,step(step n), with independent widths K,L,W. The actual source for the final step is q=columnSum e L. representation_next constructs precisely its physical successor; canonical_columns_agree identifies that successor with the supplied final canonical row.

The two hrep equalities are reversed before composition with hcols. Consequently hq0 and hq1 have the needed direction, from nextColumns q L to the actual final coefficients. The target width W>=3 and the derived nextWidth equality supply physical index bounds0 and1. No equality between K andL is imposed or inferred.

## Earlier predecessor is used only in the proper branch

The raw nongrowth branch explicitly supplies L>=3 and q0=1 before canonical_output_support is called on the SAME earlier n->step n transition, using hd andhe. Thus the support theorem's target-width premise is proved rather than assumed. Its result constrains q1. In the zero support branch the proof explicitly changes the original column equality to q1=0; in the positive branch hsecond.2.1 is exactly q1<=10. These are the correct projections of the original accepted Support definition.

Only then is the conditional raw bound applied, giving the actual final second coefficient<=9 and hence<=12. The raw growth branch independently gives<=12 and is transported by the same hq1 equality. Its source-width lower bound remains2, so no short growing source is silently discarded.

## Time and exclusion

actual196_outer_three_second_le_twelve uses the exact literal times t,t+1,t+2. Unfolding orbit identifies the second and third supplied rows with the required ordinary steps. No lower bound on t, missing predecessor, carry clock, third coefficient, or first-hit condition is inserted.

canonical_three_thirteen_excluded applies that same bound to exactly the same three rows; the explicit final second coefficient13 contradicts<=12. Its proposition concerns the target after two supplied steps. It does not claim an all-time absence of the head without those predecessors.

## Four intended types

The raw expected type retains both terminal-carry cases and the conditional nongrowth source bound. The canonical and actual expected types retain every source row and independent width. The exclusion expected type retains the additional equality to13. Every named theorem argument is applied explicitly, and all four axiom queries refer to exactly those endpoints.

No blocking issue was found in this assigned scope. The complete new2/8 gate remains solely with researcher17; SevenSix and other downstream sources are outside that scope. This source review is not a Lean compilation or kernel acceptance.
