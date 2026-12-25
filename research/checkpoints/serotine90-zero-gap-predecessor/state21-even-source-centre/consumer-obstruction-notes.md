# Bounded consumer assessment after even-source-centre profile6190

Status: preliminary mathematics and exact accepted-API reuse; no new canonical theorem is claimed. The completed6190 sourcec3891a627f19f747f90ab218f834329941560056 has independent source/API PASS117bb17c45fa9e1521c4bfa87c5b9d7639da3ce9, but its native acceptance remains pending. No source gate, inverse search, ordinary orbit search or finite graph census was run for this assessment.

## Prior-work/ownership check

Read the current issue481 metadata, latest19 comments (page109,20 per page; IDs8052736247 through8053501026), 和 current root coordination comment8045203297. The returned comments contain no exact competing claim for the minimal four-four even-source central carries or the next seven-coefficient odd-centre mod11 selector. This is a bounded issue check, not a global absence claim. Root retains Serotine ownership confirmation.

Accepted public APIs reused:
- Foundation AstraModular.even_symmetric_value_dvd11: every complete symmetric even-width word has value divisible by11. This makes the proposed even-width mod11 obstruction vacuous; no proof of it is repeated.
- SourceAlternation904e physical_four_marker_source_centre_exit: SAME-v alternating q strip and closed g ports.
- SourceExitLift131e physical_four_marker_source_exit_lift: SAME source equation, G4/7/8, outgoing g carry0 and the exact six source fibres.
- OriginalCentre afa physical_four_marker_original_source_centre_exit: atL=2v+1 the SAME-v centre is12 in phase4,2 in phase5.
- Accepted Control580266315617fa67a0153ca01d7f2026b12fb07d, original_source_centre_control: the exactL19,j6,v9 control already has q7=14,q8=4,q9=12. Its complete rows are inspected, not recomputed.

## Minimal even source: both source bits remain independent

Fix the specified SAME first-exit witness v=j+2 and L=2j+6. Let
A=q(j+1)=5+9p,
B=q(j+2)=2+9t,
wherep,t are independent bits.

The complete q word is symmetric. Its low half, including the left member of its middle pair, is
[9,9,10], then j-3 copies of9, then[4,A,B].
All source coefficients obey0..18, both outer coefficients are9, and an even-width admissible word imposes no odd-centre parity condition.

The actual source carries at cutsj+1,...,j+6 are
[0,p,t,t,p,0].
They follow successively from the six actual central coefficients
[4,5+9p,2+9t,2+9t,5+9p,4].
The prefix99,10 starts carry1 across the inner neutral9 strip and the coefficient4 resets it to0 atj+1. After the mirrored4, carry0 passes through the opposite neutral9 strip, coefficient10 creates carry1, and the final two9 columns retain it. Thus the full source terminal carry is1 independently ofp,t.

The central ordinary output digits, computed with those SAME carries, are
[5,5-p,2+p-t,2,5+t-p,4+p].
The first-growth folded values use the delayed reflection; they give
[14,9,7,4,7,9,14]
at indicesj,...,j+6, independently ofp,t.
In particular, source values B2 andB11 and preceding values A5 andA14 all disappear from the complete next paired word.

For clarity, the following complete low-half formulas result. Every listed row is reflected; for an odd width its final listed centre is not repeated.

q width2j+6:
[9,9,10] ++9^(j-3) ++[4,5+9p,2+9t], reflected with the centre pair repeated.
g width2j+7:
[10,9,0,0] ++9^(j-4) ++[14,9,7,4], odd reflection.
e width2j+8:
[1,0,10,0,10] ++9^(j-5) ++[4,4,17,11], even reflection.
h same width:
[2,1,0,2,0] ++9^(j-3) ++[15,4], even reflection.
k same width:
[4,2,0,4,1] ++9^(j-3) ++[10,9], even reflection.
m same width:
[8,4,0,8,3] ++9^(j-3) ++[1,0], even reflection.

The actual terminal-carry clock from these formulas is1,1,0,0,0. All m coefficients are<=9. Thus the paper formulas exhibit the precise obstruction: the two source carry bits p=c_q(j+2) andt=c_q(j+3) do not affect any later paired row. This complete-family derivation is preliminary until formally proved; it is not a newly accepted Lean control/family theorem. No ordinary decimal seed or196 membership is asserted.

## Next odd-centre branch: divisibility selects a unique source pattern

Now fix the distinct SAME-witness branch
v=j+3 and L=2j+7=2v+1.
These two equalities are explicit assumptions for this assessment; width2j+7 alone does not force that first-exit location.

The retained alternating strip supplies
A=q(j+1)=5 or14,
B=q(j+2)=4 or13.
The previous phase is(v-1-j)=2, hence accepted OriginalCentre forces qv=12. The complete seven-coefficient core is therefore
[4,A,B,12,B,A,4].

Its value modulo11 is
R=(2B-2A-4) mod11
 =(2B+9A+7) mod11.
For(A,B)=(5,4),(5,13),(14,4),(14,13), respectively:
R=5,1,9,5.

For an odd-width inner word, wrapping an equal outer9 pair transforms its residue byT9(R)=7-R mod11. There are j-3 neutral9 pairs between this core and the fixed outer10 pair at index2. The two outermost9 pairs cancel. The complete full-word residue is consequently
- 9-R mod11 ifj is odd;
- 2+R mod11 ifj is even.

The exact residue table is:

| A | B | coreR | full residue, j even | full residue, j odd |
|---|---|---|---|---|
|5|4|5|7|4|
|5|13|1|3|8|
|14|4|9|0|0|
|14|13|5|7|4|

Therefore complete-value divisibility by11 selects uniquely
q(j+1)=14 and q(j+2)=4.
The corresponding actual low carries are c_q(j+2)=1 andc_q(v)=0. SourceExit's phase4/G7 fibre retains qv12 and the outgoing source carry1. This is a source-carry selection, not a width contradiction.

The exact acceptedL19,j6 control580 already lies in that selected branch. Its q row is
[9,9,10,9,9,9,4,14,4,12,4,14,4,9,9,9,10,9,9],
and its accepted complete later rows match the generic physical centre profiles. No new realization is needed to reject an attempted universal exclusion of the branch.

## Precise possible new theorem

A useful new complete-word residue theorem would assume symmetric width2j+7, j>=6, the fixed full prefix99109/neutral strip beforej, qj4, q(j+1)5or14, q(j+2)4or13, and q(j+3)12, then prove
11 divides value(q,2j+7) iff q(j+1)=14 andq(j+2)=4.
A thin SAME-v physical adapter would consume accepted OriginalCentre and the retained alternating strip underv=j+3,L=2j+7, without identifying separate existential witnesses.

This seven-core residue selection is distinct from ShortCentre19e's five-core nonzero residue lemma. Its full finite-word residue bridge has not been formalized in this assessment. Root should confirm precise ownership before that authoring direction; no extra public claim has been made here.

Actions: no native/compiler/kernel replay; no artifact download/export; no refs; no new numerical search.
