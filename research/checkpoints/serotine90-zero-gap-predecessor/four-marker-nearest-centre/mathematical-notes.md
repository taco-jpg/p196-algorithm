# First marker four: exclusion of the nearest source centre

Claim: p196-r90-four-marker-seven-eight-nearest-centre-exclusion/fence1.
Public coordination: Serotine6049, after fresh sync6035 和 the bounded prior-work audit.
P196 remains unresolved.

## Complete source artifact

Module:
P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre

Complete source Git blob:
f11afef218eccdb0213dacfede7bc9963398e47e
14701 UTF-8 bytes; 368 split lines.

Ordered imports:
1. P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight
2. P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation

One public endpoint / one requested audit:
P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre.physical_four_marker_centre_bound

Every other declaration is private. There is no new finite table, axiom,
sorry, admit, native_decide, graph enumeration, inverse query, or orbit search.
Native/compiler/replay/ref mutations performed by this author: 0.

The e7a joint-port prerequisite is source/API reviewed but remains native-pending
at this checkpoint. The present complete module is also uncompiled.
Source/API review was requested from zero_gap_review; canonical acceptance is
owned by root 和 must use the eventually accepted prerequisite bytes.

## Exact public claim

For the SAME complete source q of actual width L:
- Admissible L q;
- q0=q1=q3=9,q2=10;
- 6<=j<L-4, qj<=8, 和 q_i=9 on[4,j);
- qj=4;
- g=nextColumns q L, W=nextWidth q L;
- e=nextColumns g W, N=nextWidth g W;
- the three actual terminal carries of e,h=nextColumns e N,
  k=nextColumns h N are zero;
- m=nextColumns k N satisfies m_i<=9 for every i<N;

the new endpoint proves 2*j+4<=L.

The initial two growths 和 the exact widths W=L+1,N=L+2 follow from the
existing first-marker theorem. They are not independent hypothetical edges.
The three later rows remain literal nextColumns expressions of the SAME q.
The claim concerns original first marker j, not the later State21 exit v.
It neither chooses a four-marker branch in actual196 nor establishes that
such a first marker exists. The qj7 和 j5 alternatives remain untouched.

## Reuse of accepted results

Source18df72bbc008004b433b6c36250a613d4e5b7021:
ZeroGapMarkerNeighbourRestrictions.physical_nonempty_marker_neighbour_restrictions
supplies A=q(j+1) in{5,7,8,14,16,17} 和 E=e(j+1) in{4,7,8} under qj4.
This coefficient classification is invoked directly, not reproved.

Source904e2e5ffb164039fa4b1c02b33fdda66544d053:
ZeroGapMarkerState21SourceAlternation.physical_four_marker_source_centre_exit
handles the E4 branch. Its SAME witness v satisfies v>=j+2 和2*v<=L,
which directly implies the requested bound. The new module does not import
753 merely for its already-known stronger E4 result.

Sourcee7a7648e07e6e864ac50ecd7aa5174eb8fd8cb1d:
ZeroGapFourMarkerNextSevenEight.physical_four_marker_next_seven_eight
supplies the correlated actual cut carries 和 outputs in the E7/E8 branches.
The support is never split into independently chosen transitions.

Accepted sourceda26c656778f0fb9840d203bbe777bd7e12ba71f:
ZeroGapMarkerSecondGrowth.first_marker_two_step_output
supplies the actual widths 和 full source/intermediate carry intervals.

Accepted source1bc7851ebd208b73d0c59f0039e6eaebaa3109b4:
ZeroGapMarkerOutput.first_marker_output_strip
supplies g_j=q_j+10=14. Its exact source was read for this API.

Foundation8a865176625283648a8a20dd2411ed77670eb0a2 supplies:
NormalizationBridge.admissible_next, next_column_overflow_interior,
even_center_overflow, odd_center_no_overflow, column_equation,
carry recurrence, admissible symmetry 和 coefficient bounds.

## Geometry below the only new width

Symmetry 和 the full source prefix imply2*j+1<=L. If this failed,
the reflection of qj would occur earlier 和 would be9 or10, contradicting4.

At L=2*j+1, symmetry forces A=q(j+1)=q(j-1)=9.
At L=2*j+2, symmetry forces A=q(j+1)=qj=4.
Both contradict the already accepted A-list.
Thus in the E7/E8 branch the only possible failure of2*j+4<=L is
L=2*j+3.

These elementary Nat/index facts are isolated in small private helpers.
The physical proof never invokes omega in its large full-history context.

## Literal centre coupling at L=2*j+3

Put u=j+2. The actual g width is W=2*u, 和 the actual e width is
N=2*u+1. Actual g symmetry gives G=g(j+1)=g(u).
The first-marker g ports give carry g j=0, carry g(W-j)=1,
和 g_j=14, hence carry g(j+1)=1.

Let c=carry g u=(G+1)/10,
d=carry g(u+1)=(G+c)/10,
o=DecimalDigits.output g u.
The bound G<=18 implies d=c; this is one private one-variable quotient fact.

The SAME overflow emission atj+1 is
E+10*(c+1)=G+14+1+d.

The RIGHT middle column equation is
o+10*d=G+c.

Foundation.even_center_overflow is
C=e(u)=2*o.

Consequently C+10=2*E. All equalities are derived from the supplied actual
word, not stipulated as detached scalar compatibility conditions.
The code explicitly qualifies DecimalDigits.output at both occurrences.

A review concern about requiring c=1 was resolved: replacing the right
middle output with the left one would incorrectly give2G+2. The actual
right output gives C+20*c=2G+2*c. Therefore d=c is sufficient and no
additional G>=4 or c=1 premise is needed. The saved source never made
the incorrect substitution.

## E7: actual reflected carry contradiction

Coupling forces C4. The joint support has carry e u=0.
Since N-u=u+1, the actual reflected e cut is
carry e(u+1)=(4+0)/10=0.

The E7/delta0 support branch supplies carry h u=1 和 carry h(u+1)=1.
The actual odd-centre emission supplies h_u=2*((4+0)%10)=8.
Its actual carry recurrence instead gives carry h(u+1)=(8+1)/10=0.
The alternate delta1 support branch contradicts the same e-cut equality.

## E8: actual final centre fourteen

Coupling forces C6. The joint support supplies
carry e u=0, carry h u=1, carry k u=1.
Three literal odd-centre formulas give
h_u=12, k_u=6, m_u=14.
The supplied global final bound applies at u<N 和 contradicts m_u14.
No fourth nongrowth, unsupported centre symmetry, or independent carry
choice is used.

## Durable progression 和 review boundary

Substantive partial:
a7913352fe62997d0b067c3f4e849df9caa11d8f,7247B,182 split lines.
It already contains the complete private coupling 和 both centre
contradictions; its proof text is retained unchanged in the complete source.

Prior mathematical/API/ownership assessment:
269dc6f742920842ead438166a18ab3a1ba6e919.
That bounded lookup covers the exact nearby accepted APIs,16 recent
Issue481 comments, 和 researcher90's live coordination comment.
Root then acquired the precise claim6049; this author created no competing
claim, public issue announcement, ref update, or native lane.

Frozen ActualMarkerCentre746b 和 its reuse notesbe069 remain separate.
The current module needs no numeric time or mod11 premise and does not
repeat that actual-time5 absorption composition.
