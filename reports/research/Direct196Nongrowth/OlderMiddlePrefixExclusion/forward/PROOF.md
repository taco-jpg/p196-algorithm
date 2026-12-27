# Forward obstruction at the sixth H coefficient

## Exact scope

The new module is P196.Direct196Nongrowth.NongrowingSixThirteenPrefix. It imports only the accepted Foundation source. Both public endpoints have eight arguments. They use the actual nongrowing H-to-G transition, not the different growing predecessor relation.

From the retained H prefix [4,14,2,16,6], only H3=16 and H4=6 are needed. Under Admissible W H and 6<=W, the first endpoint additionally assumes carry(H,W)=0 and nextColumns(H,W,4)=13. It concludes:

H5<=9, carry(H,W-5)=0, and carry(H,4)=1.

The companion instead assumes H5=18 and concludes nextColumns(H,W,4)=14.

## Universal argument

Let c=carry(H,3), b=carry(H,W-5), and z=carry(H,W-6). All are actual bounded carries.

H3=16 gives carry(H,4)=floor((16+c)/10)=1. Symmetry at position5, together with W>=6, gives the exact reflected recurrence b=floor((H5+z)/10). The proof uses explicit equalities W-1-5=W-6 and W-6+1=W-5 before applying carry recursion.

The accepted folded_emission_no_overflow identity at position4 then gives
G4=(6+1)%10+(6+b)%10=13+b.

Thus G4=13 forces b=0. The reflected recurrence yields H5+z<10 and hence H5<=9. Conversely H5=18 gives b=1, so G4=14.

No scalar table or assignment census is required. Width>=6 supplies every interior index. There is no selected-Q or center hypothesis.

## One concrete changed input

Setting both decimal digits contributing to H5 to9 in the central-zero witness gives:

H = 4929694912790100090907050
H first6 = [4,14,2,16,6,18]
G = 5436785812801072285876344
G first5 = [9,8,6,12,14].

The actual low carry4 and reflected carryW-5 both equal1. This one new numeric diagnostic illustrates the universal output14 consequence; it is not the proof of the universal theorem.

## Integration and status

Root separately owns the backward older-prefix implication requiring H5=18. That implication is not proved or admitted here. If its exact hypotheses are supplied, this forward bound is the direct conflict with the retained G4=13 prefix. Support owns the whole actual-family wrapper.

Both complete public types are written literally in ImportedAudit.lean.txt, followed by both axiom queries. The source and audit remain SOURCE_ONLY_UNCOMPILED; no Lean compile, replay or audit has been run by this agent.

CHECK_SOURCE.js and COMPLETE_INPUTS.json give a portable source/API/DATA assessment. Two actual cloud executions produced byte-identical reports with83 checks and11 findings. The program checks exact source/audit pins, the Foundation identities, the proof composition, interval algebra, and the single changed numeric diagnostic. It performs no carry-assignment search, original-model reconstruction, backward ancestry test, provider-original action, or ref mutation.
