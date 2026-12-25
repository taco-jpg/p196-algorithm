# Closest source centre for a first marker four — bounded assessment

Status: preliminary mathematical argument / API gap audit.
No new Lean theorem, native execution, graph census, orbit search, inverse query,
or ref mutation was performed. No new direction is claimed by this child.
This assessment is separate from frozen ActualMarkerCentre746b.

## Candidate statement

Use exactly the assumptions of
ZeroGapMarkerNeighbourRestrictions.physical_nonempty_marker_neighbour_restrictions:
Admissible L q, source prefix q0=q1=q3=9,q2=10, 6<=j<L-4,
qj<=8, q_i=9 on[4,j), the SAME q->g->e two growths,
three actual zero terminal carries e->h->k->m at their common width N,
和 m_i<=9 for every i<N.
Add qj=4. The proposed conclusion is 2*j+4<=L.

The genuinely new closest-centre case is L=2*j+3 with E=e(j+1)=7 or8.
The source-four/E4 branch already has stronger accepted width consequences.

## Accepted APIs / exact scope

1. ZeroGapMarkerNeighbourRestrictions source18df72bbc008004b433b6c36250a613d4e5b7021:
   physical_nonempty_marker_neighbour_restrictions gives, when qj=4,
   A=q(j+1) in {5,7,8,14,16,17} 和 E in {4,7,8}.
   physical_four_marker_next_four is conditional on BOTH qj4 和 E4.

2. ZeroGapMarkerSecondGrowth sourceda26c656778f0fb9840d203bbe777bd7e12ba71f:
   first_marker_two_step_output supplies actual q/g carry intervals,
   carry q L=1, W=L+1, carry g W=1,N=L+2, e_j=q_j,
   和 the full inherited prefix. Its source-marker strip dependency supplies
   g_j=q_j+10, hence g_j=14 here.

3. Accepted SourceAlternation904e2e5ffb164039fa4b1c02b33fdda66544d053:
   physical_four_marker_source_centre_exit gives the SAME E4 witness
   v>=j+2 with2*v<=L. This already excludes L=2*j+3 in that branch.

4. Accepted EvenCentre75306eeac42b7d9a5d56099e008722fa9884cabf:
   physical_four_marker_source_strict_centre_exit strengthens that SAME E4
   witness to2*v<L. Thus E4 already gives2*j+5<=L.
   Do not present this old width consequence as new mathematical progress.

5. Source/API-reviewed, still native-pending SevenEight:
   e7a7648e07e6e864ac50ecd7aa5174eb8fd8cb1d,
   ZeroGapFourMarkerNextSevenEight.physical_four_marker_next_seven_eight.
   It binds the SAME six actual cut carries atj+2 andN-(j+2),
   plus h/k/m outputs atj+1. The support is correlated, not independent edges.
   Review8ad1d2c76195db7163e5b8703802bb4f704eb3cb is source/API PASS.

6. Foundation:
   even_center_overflow, odd_center_no_overflow, folded_carry_transition,
   next_column_overflow_interior, carry_bounded, column_equation,
   NormalizationBridge.admissible_next.
   These give the actual central coupling; no automaton lemma is needed.

The existing OriginalCentre profile is for State21 atv with
N=2*v+3 andC+20=2*A. At the present v=j+1, the actual e high boundary
is0 rather than1, 和 the relevant coupling isC+10=2*E.
Its theorem therefore cannot be transplanted to this case.

## Exact actual centre coupling at L=2*j+3

Put k=j+2. Then W=2*k is the actual g width, while N=2*k+1 is
the actual e/h/k-row width (write the third row as Krow to avoid naming
collision with the index k). The e centre is index j+2.

Let
A=q(j+1), G=g(j+1)=g(j+2), E=e(j+1), C=e(j+2).
The g equality is the SAME complete g word's even-middle symmetry.
The marker port gives carry g(j+1)=1.

Write c=carry g(j+2)=(G+1)/10,
d=carry g(j+3)=(G+c)/10.
With G<=18, c is a bit. If c=0 then G<=8 andd=0; if c=1 then
d=(G+1)/10=c. Therefore d=c.

The actual second-growth overflow equation atj+1 gives
E+10*c=G+5+d.
The actual even_center_overflow at indexk gives
C=2*((G+c)%10).
Together withd=c these imply
C+10=2*E.

This narrow physical coupling has no source-centre residue or mod11 premise.
In particular E4 is impossible here sinceC is nonnegative, consistently
with the already accepted E4 width theorem.

A separate hand check using the accepted A-list 和 admissible q-centre
evenness leaves A8/14/16. Actual first/second growth gives:
A8 -> G12,E8,C6;
A14 -> G9,E5,C0;
A16 -> G11,E7,C4.
The E5 row is excluded by the accepted E-list. These are direct substitutions,
not a new finite census; the generic coupling above avoids needing this list
as a new scalar theorem.

## E7 contradiction through the SAME joint ports

C+10=2*7 gives C4.
SevenEight supplies carry e(j+2)=0.
Since N-(j+2)=j+3, the ACTUAL reflected e cut is
delta=carry e(j+3)=(C+carry e(j+2))/10=0.

The E7/delta0 support row gives:
h(j+1)=14, carry h(j+2)=1, epsilon=carry h(j+3)=1.
But odd_center_no_overflow for e gives h(j+2)=2*C=8.
The actual carry recurrence then gives
carry h(j+3)=(8+1)/10=0, contradicting epsilon1.

## E8 contradiction at the actual final middle

C+10=2*8 gives C6.
Again delta=carry e(j+3)=0.
The E8/delta0 support row gives carry h(j+2)=1,
carry Krow(j+2)=1.
Actual odd-centre emissions give
h(j+2)=2*6=12,
Krow(j+2)=2*((12+1)%10)=6,
m(j+2)=2*((6+1)%10)=14.
This contradicts the globally small final row at its actual middle.
If desired, the same equations also recover epsilon1,zeta0,
h(j+1)=16,Krow(j+1)=13,m(j+1)=6; these extra outputs are unnecessary.

## From the exact-width obstruction to the stated bound

The elementary left-prefix/symmetry argument first gives2*j+1<=L.
This is the geometry already used in the narrow actual-marker transport.
Under the present purely physical assumptions:
- L=2*j+1 forces A=q(j+1)=q(j-1)=9, outside the accepted A-list.
- L=2*j+2 forces A=q(j+1)=qj=4, outside that list.
- L=2*j+3 is excluded by the centre coupling andE7/E8 arguments above.
Thus2*j+4<=L is plausible without requiring a numeric time/mod11 premise.

Alternatively, an actual-history consumer can reuse frozen746b's
2*j+2<=L and only eliminate the remaining two widths.
This avoids redoing its actual-time absorption composition.
Root should select the narrow final statement before new source authoring.

## Bounded ownership / duplication check

The exact accepted andpending APIs above were read from saved immutable
source bytes. No exact all-E closest-centre theorem appears in those sources.
Peer zero_gap_review independently reports no such endpoint or other owner
in its reviewed lane; it confirms E4 is already excluded by accepted904.

Recent Issue481 pages108-109,per_page20, were read. After the earlier audit's
last comment8052270209,16 new comments ran from8052323313 through8052736247.
Their complete bodies were searched for this exact marker/closest-centre
scope; no corresponding owner/result was identified in those16 comments.
The live researcher90 coordination comment8045203297 was also read:
it assigns the seven/eight support to90 andthe actual selected K4 consumer
to88, preserving qj7 andj5 as separate unresolved cases.
This is a bounded check, not a claim of global absence. Parent retains
Serotine synchronization/claiming/publication authority before authoring.

No qj7 orj5 exclusion is proposed. No first-marker existence or actual196
all-time conclusion follows from this conditional width improvement.
