# All-width autonomous-head obstruction to Opp9 A/B renewal

2026-12-31 Pacific / 2027-01-01 UTC. **Paper proof, exact arithmetic cross-check; not Lean kernel checked. No decimal Lychrel existence claim.** Parent: ../opp9-four-flat-recovery-20261231/README.md. Here A=GFFFF and B=GF, using the true physical overflow at every step. This removes the entire proposed recurrent A/B calendar with infinitely many A, even for fully asymmetric, unbounded or contact-changing internal stacks. It is a head-only obstruction, not a cap enumeration.

## 1. Exact first two ordinary pair coefficients

Let (p,r) be the first two folded pair coefficients of an actual decimal row of width >=4, so 1<=p<=18 and 0<=r<=18. Let b in {0,1} be the actual high incoming carry at r, and c=floor((r+b)/10) the high incoming carry at p. Then actual growth g=floor((p+c)/10). With the true low head carry0, the exact new first two coefficients are

    F: (2p+c, (r+floor(p/10)) mod10 + (r+b) mod10)
    G: (p mod10+1, (r+floor(p/10)) mod10 + (p+c) mod10).

These follow from the original carry equations, including the G one-column delay. The first two pairs are ordinary at every subsequent clock by increasing width. The proofs below allow either b when needed, which overapproximates actual heads without assuming any artificial choice can occur.

## 2. Complete classification of a return from one A to the next through B blocks

Every A source has p=10, since its G must emit 1 to allow four F. At the end of A the head is 16,17 or18 (four F after leading coefficient1). On B the head p>=10 maps to 2p-18+c' for p<=17, and to18 for p=18; c' is the high incoming bit at the intermediate flat head. A B source9 is impossible because G would emit10, requiring G again.

For a second A, the head must return to10. A B tail starting18 cannot leave18. A tail starting17 must at some point use B to descend to16. At this descent, the intermediate G head8 has second coefficient s >=7, from s=(r+1) mod10+7+c. The following F has c'=0 (to give16), so s+b'<=9. Its second coefficient is 2s+b' >=14. Thus the new head is (16,r) with r>=14. From such a head, the next G gives head7, second coefficient r-2>=12, since c=1 and r in14..18. The following F must give head15, not14. A B tail which visits15 cannot subsequently reach10: its next head is12 or13, then 6..9, from which no B and no A can follow. (For 12 or13, the formula gives6,7,8,9.) Therefore no A-to-A return can start its B tail with17.

The only remaining possibility is that A ends at16 and the B tail has exactly two blocks, taking 16->14->10. From (16,r) at the first B source, G gives head7 and second coefficient s>=6. Its F has c'=0 (to give14), so s<=9 and the resulting second coefficient R=2s+b' is >=12. At head14, the next G emits head5 and second coefficient R-4, since R in12..18 and c=1. The next F must have c'=0 (to give10), forcing R<=13. Thus R=12 or13, s=6. The formula s=(r+1) mod10+6+c forces r=9 and c=0 (the other formal residue19 is outside range). This proves the intermediate A endpoint must be exactly (16,9).

During the four F clocks of A, the first coefficient doubles exactly (1,2,4,8,16), with c=0 at each of the four sources. The second coefficient must therefore evolve as r' = 2r+b with no wrap, since r+b<=9. To end at9 after four doublings it starts at0, and the four actual high incoming bits b must be 1,0,0,1. At the opening G from p=10, the second output (r+1) mod10+c is zero iff r=9 and c=0. Hence the A source is exactly (10,9).

The last B's F source has head5 and second coefficient8 or9. Its actual c'=0 makes the final second coefficient 16,17 or18. Thus every actual A-to-A segment of form A B^k has

    k=2, source (10,9), endpoint (10,r) with r in {16,17,18}.

All source/target head sets above are exact necessary conditions, not a claim that every allowed carry trace can be realized at a true finite center.

## 3. All-time consequence and pivot

A third A separated from the second by only B blocks would require the second A source to be (10,9), contradicting the endpoint r in16..18. Consequently every actual calendar in {A,B}* has at most two A occurrences, starting from any row with two ordinary pairs. This excludes recurrent four-flat recovery interspersed with single-pop GF resets, regardless of flank asymmetry, gap motion, stack width, true center strategy or initial stock. The seven-clock physical motif of the prior checkpoint is valid but cannot be extended by these block types into an indefinitely variable calendar. The result does not exclude an eventually strict GF history, other clock blocks, or general Lychrel seeds.

The useful replacement lane is a GFFF recovery block with a different tip (not necessarily normalized tip4 at its end), plus additional block types. In particular a GFFF block cannot be treated as a shortened A restoring4 after a missed pop (the previous proof forbids that); it must use a genuinely different intermediate tip and later recovery. The existing strictGF work is separate and not duplicated here.

The original reverse-add semantics were not changed. A small exact arithmetic audit of the head transitions is supplied separately, as a cross-check rather than the proof. No Lean 4.19 executable or official checker available in this runtime. Public sources and current repository README still report decimal existence open.
