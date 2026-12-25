# Short four/four centre: complete-value residue obstruction

Claim: p196-r90-four-four-short-centre-mod11-exclusion/fence1.
Source-only complete draft; native/compiler/replay/ref mutations: 0.
P196 remains unresolved.

## Exact complete source

Module:
P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre

Git blob:
19e296fe824e5500e9030eba2acba593b36d1156
12894 UTF-8 bytes;309 split lines.

Ordered imports:
P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre
P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre

Two public endpoints / two requested audits:
P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre.short_four_four_centre_residue
P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre.physical_four_four_centre_bound_mod_eleven

All other declarations are private. DecimalDigits.value 和
DecimalDigits.value_shift are explicitly qualified.
No optional actual-time transport endpoint is included.

## New residue endpoint

For any complete symmetric Nat coefficient word q of width2*j+5, j>=4,
suppose its left prefix is9,9,10,9 followed by9 through indexj-1,
qj=4, q(j+1) is5 or14, 和 q(j+2)=2.
Then
value q(2*j+5)%11 is2,5,6,or9.

The endpoint explicitly quantifies complete finite symmetry at width2*j+5.
It does not require an ordinary seed, decimal digit bound, admissibility,
or a divisibility assumption. Values outside the finite word are unused.
The later physical adapter supplies exactly this finite word.

## New physical composition

Use the SAME complete q/g/e/h/k/m history as the accepted four-marker
source-centre theorems:
Admissible L q; prefix9,9,10,9;6<=j<L-4; neutral9 on[4,j);
qj=4; actual two growths q->g->e; three actual nongrowth carries0
through e->h->k->m at their common actual width N;
m_i<=9 for everyi<N; 和 e(j+1)=4.
Add the explicit complete-word premise11|value q L.

The new endpoint concludes2*j+6<=L.

It does not assert that every actual K4 history selects source4/next4.
The qj7, j5, 和 source4/next7-or8 alternatives remain outside this result.
The same q, same physical widths, same future rows, 和 same
complete-value divisibility are retained; no independent local edges
or arbitrary centre profile is substituted.

## Accepted foundations reused

1. Source75306eeac42b7d9a5d56099e008722fa9884cabf:
   ZeroGapMarkerState21EvenCentre.physical_four_marker_source_strict_centre_exit.
   Its SAME witness v>=j+2,2*v<L gives the already accepted lower bound
   2*j+5<=L. This bound is not reproved as new centre mathematics.

2. Sourceafaecfac56e382a67d100466fd340d880ab021dd, actual acceptance6069:
   ZeroGapMarkerState21OriginalCentre.physical_four_marker_original_source_centre_exit.
   At hypothetical equality L=2*j+5, its own SAME witness is forced to
   v=j+2 by v>=j+2 和2*v<=L.
   Therefore L=2*v+1 和 v-1-j=1. Its accepted conditional returns
   q(v)=2, hence q(j+2)=2. No original-centre parity/profile proof is repeated.

3. Source1a697e7d6fec2473d9a9340e5da396d29e63c88d:
   ZeroGapMarkerState21SourceNeighbours.physical_four_marker_source_two_neighbours.
   Projecting its accepted SAME-history disjunction gives q(j+1)=5 or14.
   The source-pair finite proof 和 its exceptional source9 case are not rerun.

4. Foundation8a865176625283648a8a20dd2411ed77670eb0a2:
   DecimalDigits.value, DecimalDigits.value_shift,
   AstraModular.ten_pow_mod99, 和 Nat.mod_mod_of_dvd.
   Existing power residues are reduced from modulo99 to modulo11 at even
   exponents. No new orbit absorption theorem is proved.

## New finite-word argument: peeling equal outer pairs

For a word of odd total width L+2, with equal actual outer coefficientD,
where the inner length L is odd, value_shift gives
value q(L+2) =
D +10*value(inner q)L +D*10^(L+1).
The accepted even-power residue is1 modulo11.
Thus one actual outer pair sends inner residue r to
(2*D+10*r)%11.

This step explicitly uses (L+1)%2=0. The neutral-shell induction has
inner lengths2*k+5, so every pair has the required parity.

The complete five-column centre [4,A,2,A,4] has residue
10-2*A modulo11:
A5 gives0; A14 gives4.
These are two closed arithmetic normalizations in the proof.

A neutral9 pair sends r to(18+10*r)%11.
The four-element invariant{0,3,4,7} is preserved:
0 maps to7,7 to0,3 to4,4 to3.
Induction on the actual number of symmetric outer9 pairs proves the
invariant for every complete neutral shell. The symmetry, prefix,
marker, neighbour 和 centre equalities are shifted together in each step.

Remove the fixed outer pairs at indices0,1,2 from the original word.
The remaining word has width2*(j-3)+5 和 precisely the neutral-shell
structure above. Its residue is in{0,3,4,7}.
Reattach the inner10 pair, then the two outer9 pairs.
The complete residue lies in{2,5,6,9}; in particular it is nonzero.

This differs from old098c's single central low-spike polynomial.
No value_add/spike reconstruction is copied. The new proof handles an
actual five-column centre plus arbitrary neutral shells via value_shift
和 a structural induction. Its four closed arithmetic cases are proof
normalization, not a new graph, inverse, or orbit census.

## Physical contradiction at the only remaining width

The old strict bound leaves only L=2*j+5 as a possible failure of
2*j+6<=L. The accepted witness/profile APIs above supply q(j+2)=2
和 q(j+1)5-or14 on that exact SAME source.
Admissible symmetry supplies the residue endpoint's complete-word symmetry.
Its nonzero residue contradicts Nat.mod_eq_zero_of_dvd applied to the
explicit11|value q L premise.

All Nat width/phase arithmetic is isolated in small private helpers.
The large physical wrapper has no broad-context omega call.
In particular the phase v-1-j is rewritten before substituting v=j+2,
avoiding an opaque Nat subtraction simplification.

## Bounded prior-work / ownership review

The inspected public Foundation residue APIs are ten_pow_mod99,
reflected_mod99, even_symmetric_value_dvd11, value_shift, value_congr,
value_add, 和 value_scale. No exact odd five-column centre residue
endpoint was present in that bounded inspection.
Old MarkerCentre098c is the different low-single-centre obstruction.
Accepted753/afa/1a697 give the required physical data but do not assert
this new short-profile nonzero residue.

Zero_gap_review independently checked the shell arithmetic 和 those
prior API distinctions. Parent acquired the precise new claim 和 owns
public coordination; this child created no competing claim or issue.
No global absence or sharpness claim is made.

## Durable partials 和 status

First substantial private-shell source:
b16907fd35ea3ce12b1d581df78fd169d527004f,4887B,130 split lines.
Independent bounded source/API review PASS was received for that partial.

Complete residue endpoint partial:
13aa8379efc4dcf458a9e23a4daaf9188cc22b9c,9037B,228 split lines.

Complete final two-endpoint source:
19e296fe824e5500e9030eba2acba593b36d1156.
Its full independent source/API review is pending; canonical compilation,
first official replay 和 imported endpoint audits remain pending.

No sorry, admit, custom axiom, native_decide, new control word, numerical
orbit extension, source ref activation, or compiler execution is present.
Frozen746b, accepted e7a, 和 nearest-centre f11a are unchanged.
