# Actual [10,3,11,9]: complete incoming history

## Status and scope

This is a new source-only Lean candidate. No Lean compiler, kernel checker, native gate, object acquisition, supplier rebuild or accepted-proof replay was run. Its single public theorem assumes only a canonical row of the orbit of 196 and the exact four-column head [10,3,11,9]. The complete expanded predicate derives the width and clock bounds and retains one selected actual predecessor with its own width, all column maps, all four physical cuts and both incoming modes.

Root assigned the complementary branch left by the earlier 1451 analysis and emphasized the legal growing source9/low1zero case. The present scalar derivation, width proof, source and audit were authored in issue_frontier. Root's prior observation is attribution, not an independent review or native acceptance.

## Original local equations

For a nongrowing cell, the existing accepted NgCell API records x<=18, both carries<=1, lowOut=(x+lowIn)/10, highIn=(x+highOut)/10, and y+10*(lowOut+highIn)=2*x+lowIn+highOut. Applying the accepted old inverse to emitted10,3,11 gives source5,1,15 with low ports0,0,1 and far ports0,1,1. The remaining emitted9 cell has lowIn=highIn=1; its complete bounded equations force source14, lowOut1, farOut0. The existing neutral-nine low0 cases are different, so no such alternative was silently substituted here.

Thus the nongrowing source is exactly [5,1,15,14], with low0011 and far0110. The complete NoOverflow relation is preserved.

For growth, the accepted special head10 frame gives source0=9, low1=0 and the complete OverflowTail. The reverse carry at the outer cell forces far1=1. The second output3 is source1%10+(9+1)%10, hence source1 is3 or13; its physical reverse carry excludes3. Thus source1=13 and low2=1. The two existing accepted growing_source_balance instances (A,B,p)=(4,7,1) and (7,2,a) give the remaining source columns7+9*a and2+9*b, low3=a andlow4=b. The physical far carries are1,a,b,f, with all three bits retained. The final reverse equation SevenColumn.carry(2+9*b)f=b is retained.

All eight local growing bit profiles survive. The script independently enumerates the original carry equations and obtains exactly the single nongrowing profile and these eight growing profiles. It does not query the actual orbit or replay an old certificate.

## Derived widths and clocks

The accepted actual three-column room lemma gives current n>=5. Current n=5 would put odd11 in the center, contradicting the existing canonical admissibility parity field; therefore n>=6. The canonical predecessor is selected once. The standard nextWidth inequality then gives its own R>=5.

In the nongrowing mode, R=n. At R=6, source columns15 and14 are reflected partners, a contradiction. At R=7, the physical far4 is the low3 carry, but these are0 and1. At R=8, far4 is low4, again0 and1. Therefore R=n>=9.

In the growing mode, R+1=n. At R=5, reflection would equate13 with2+9*b. At R=6, it would equate7+9*a with2+9*b. Neither equality holds for binary a,b. Hence R>=7 and n>=8. At R=7, central parity forces b=0 and the coincident physical ports force f=a. At R=8, they force f=b. These implications are retained, rather than used to delete their live cases.

The accepted actual_width_five_three theorem on the SAME predecessor gives3<=t-1, hence4<=t. No new clock premise is introduced.

## Boundaries that remain live

The local symmetric source [9,13,7,2,7,13,9] at R=7 realizes a=b=f=0. The other source [9,13,16,2,16,13,9] realizes a=1,b=0,f=1. Both have the exact required physical carry pattern and emit the target head. These are admissible local examples, not actual orbit occurrences. They prevent a claim that the growing source must have width8 from these constraints alone.

The local nongrowing width9 sources [5,1,15,14,D,14,15,1,5], with D=0,2,4,6,8, also satisfy the recorded equations. The candidate therefore does not assert R>=10 or a complete103119 exclusion.

The existing nine_thirteen transport located by the bounded dedup concerns [9,13,8+9*b,10,9]; its third8/17 family does not cover7/16 here. The accepted five_one mode supplier could support a later nongrowing continuation, but no unproved descendant is included in this public theorem. Initial local exploration alone did not close all descendants and is not promoted to actual history.

## Same-row and dependency guarantees

The public proof calls previous_columns exactly once. Every mode, canonical witness, width equality, complete map, OverflowTail/NoOverflow relation, bit, cut and small-width implication refers to this same r,R. It never selects an independent history to strengthen that row.

The exact source imports Lean, accepted BTenEighteenZeroNineReturn and accepted Actual196BandP1EscapeRestriction. The minimal existing project closure has138 providers plus this target,139 nodes and210 project import edges, with Lean andStd as standard roots. All138 provider rows remain literal records from the existing source plan. Original historical three-stage qualifications are not upgraded. There is no pending mathematical parent.

Eight private accepted APIs are accessed through the official Lean.mkPrivateNameCore mechanism, including NgCell together with ng_cell. No accepted helper proof body is copied into the target source. The full supplier declarations are retained only as review references. Public accepted balance, canonical predecessor, room, clock and prefix APIs are reused directly.

## Caller limitation and ownership

The earlier actual1012119 source remains separately pending and unchanged. No unrestricted565, actual1451 or actual10459 exclusion follows from this return alone. The candidate supplies the complementary actual103119 predecessor classification; any later caller closure must attach it to the original supplied history and resolve every retained branch.

Fresh bounded dedup read the138 complete retained source texts and184 recent Issue505 comments. Exact named/head searches found no matching supplier. This is not a claim of exhaustive repository absence. The precise source assignment was appended to owned comment8195182063 after exact before/after readback; Root's8136809071 was not edited.
