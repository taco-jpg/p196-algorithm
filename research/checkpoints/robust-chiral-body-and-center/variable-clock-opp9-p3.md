# Variable-clock Opp9-to-chiral-p3 seam: exact slips and finite-block debt

2026-12-31 Pacific. **PAPER PROOF + exact finite arithmetic audit, not a newly
kernel-checked Lean theorem; no decimal Lychrel seed.** Original reverse-and-add
only. This is the local moving-junction problem with arbitrary actual F/G choices,
not the fixed-calendar spatial exterior search. Source definitions:
[FoldedCarryTransducer](../../../lean/P196/FoldedCarryTransducer/Definitions.lean).
The known robust 54-profile body is [RobustChiralRing](RobustChiralRing.lean).

## 1. Exact ring phase and genuine local interface recurrence

Use exterior-to-center pair coordinates. For an ordinary column q_i let l_i,h_i
be the ascending and descending carry at cut i, a_i=q_i+l_i-10l_(i+1),
b_i=q_i+h_(i+1)-10h_i. F emits a_i+b_i, G emits a_i+d_i where d_(i+1)=b_i.
At an opposite-nine stock the port is (l,h,d)=(e,1-e,9e), with d relevant on G.
Both carries propagate through a 9, and all earlier stock cells stay 9.
At the first off-nine column x, e=1 iff q_x<=8; e=0 iff q_x>=10.

A useful closed form for every robust p3 phase is: j is the unique nine's
position modulo 3 and the row at positions j,j+1,j+2 is (9,9+u,9-u) with
u in {-9,...,-1,1,...,9}. Direct substitution in the above original digit
equations gives

    F: j' = j,       u' = 2u - 11 sign(u).
    G: j' = j - 1,   u' = 10 sign(u) - u.

These hold in fixed physical coordinates. In particular after the first F,
u is odd, the ten signed odd representatives are exactly the nonzero
residues modulo 11, and F doubles that residue (order 10 modulo 11).
If the canonical front advances d columns, its relative phase is
j' = j - g - d mod 3. Thus any recurrent interface profile must satisfy
D+G=0 mod 3, regardless of the ordering of its flats and growths. The
condition is for return to the SAME relative p3 phase; a phase permutation
can instead be tracked explicitly.

At a growth the first off-nine output is q_x-10 for e=0 and q_x+10 for e=1;
it is never 9. Consequently d=0 and e'=1-e on **every G**, independent
of the finite collar and of all deeper interfaces. F can advance the front
only when its first output becomes 9; this needs q_x=4,e=1,h_(x+1)=0
or q_x=14,e=0,h_(x+1)=1. These are exact local necessary conditions.

Let C be the shortest finite deviation prefix in front coordinates, r the
right periodic p3 row in those coordinates, so q_i=C_i for i<|C| and
q_i=r[i%3] otherwise. Require q_0!=9 and C's final cell, if any, differ
from the periodic row. Compute the next genuine row using the left Opp9 port,
the specified common F/G clock and the actual right p3 carries. Each nonnine
fixes its carry independently of the incident carry; the body has no adjacent
nines. Thus both carry streams synchronize with the periodic row within two
columns of entering it; the one-position growth delay adds at most one.
A halo of four body columns therefore contains every disturbance beyond C.
Trim the leading nines, shift the ring by the exact trim, and trim the
matching suffix. This deterministic recurrence is independent of the
lengths of adequately separated stocks, and valid in a full finite word
as long as the required body halo and previous nine are genuinely present.

For a zero-collar junction F always preserves a zero collar and d=0;
G preserves it iff the nine lies immediately before the first off-nine
cell (j=2 in front coordinates). Then j'=1. No second G can preserve
a zero collar, since F fixes j. A positive finite decimal orbit must have
infinitely many G (each positive integer increases strictly), so a
permanently pure junction cannot be a Lychrel construction.

There IS an exact growth slip with a short transient collar. At the
pure profiles (4,9,14) and (14,9,4), replacing F by GF gives the very
same next pure profile in the new front coordinates, with net advance
two columns instead of zero. Indeed G creates one deviation at the
nine-position and F removes it, stripping exactly two nines; compare
the original transition calculation in the script. The clock ordering
is genuinely variable locally, but its velocity is wrong for a physical
center (two pairs per growth instead of one half).

## 2. All-time obstruction for canonical collar width at most two

Run [variable_clock_opp9_p3.py](variable_clock_opp9_p3.py). The calculation
enumerates all 54 right ring profiles, all legal shortest collars of
length <= K, and both actual local F/G equations, retaining an edge
only if the canonical successor remains within K. It does NOT choose
an artificial right carry: padding lies well beyond the synchronization
halo. It also independently realizes all K=2 input states and both clocks
with real two-coefficient heads (2+10g,2+10e), five nines, the exact local
collar and a long periodic body, at both true center parities. It compares
the new local row with ordinary integer n+reverse10(n). This tests local
physical correctness, not recurrent head or center compatibility.

Exact local execution:

    K=0:    36 states,    54 edges, 2 cyclic SCCs
    K=1:   972 states,   574 edges, 3 cyclic SCCs
    K=2: 18468 states, 10710 edges, 6 cyclic SCCs
    73872 direct integer controls (K=2, both clocks, both parities)
    GF/F replacement exact at both complementary profiles

The complete simple-cycle counts by (clock length, G count, total advance):
K=0: (10,0,0) x2.
K=1: (10,0,0) x3, (11,1,2) x2, (12,2,4) x1.
K=2: (10,0,0) x6, (11,1,2) x2, (12,2,4) x1.

Every cycle satisfies D=2G. The arithmetic result gives an all-time
consequence even for a nonperiodic switching sequence: erase closed
subwalks from any finite path, each erased portion having zero total
weight d-2g. The residual simple path has length below the finite
state count, hence its weight is uniformly bounded. Thus
x(T)-x(0)=2G(T)+O(1) on any infinite width<=2 canonical path.

A genuine full word has pair count m(T)=m(0)+floor((epsilon+G(T))/2),
where epsilon is its initial length parity. Its ordinary front satisfies
x(T)<=m(T). Infinitely many G then contradict the preceding equality.
This excludes every variable calendar in this small-collar format,
not just periodic masks or fixed shifts. The same result applies with
any finite number of other stocks outside the persistent local junction,
provided the required Opp9 port and p3 halo remain genuine. It does not
exclude larger/growing collars, contacts or a non-p3 body.

## 3. Phase-slip debt for arbitrary chains and known wire schedules

This is a separate finite-block extension of the already checked
[P11WireNoGo](../../../lean/P196/MovingWall/P11WireNoGo.lean) and
[P12WireNoGo](../../../lean/P196/MovingWall/P12WireNoGo.lean) potentials.
It does not assume that a finite segment can be extended forever with
its old calendar.

For a certified trie, let its live potential be p in [0,M], let R be
the largest dead rank, and define a total potential on dead leaves by

    P(dead r) = M + num*(R+1-r),   P(live p)=p.

The existing checked edge rule is p+num <= den*dx+p' on live->live;
dead->dead strictly decreases rank, dead->live is prohibited, and
live->dead is unconstrained. The new definition ensures the same
inequality on every genuine edge, including live->dead (new potential
>=M+num). Thus it telescopes over FINITE segments without any
never_dead assumption. The source blobs and exact constants read on
main were P11 a2675b8f19d60890bddebda61755b176ba5493f3:
(num,den,M,R)=(3,11,50,24); P12
e8c6777c3d102a18237e93d7ac9ff49b6c4080ea:
(13,96,193,17).

Scale both potentials to denominator 1056 and correct them for actual
center motion: Q_phase=(1056/den)*P+H_phase with H_0=0 and

    H_(t+1)-H_t=528*g_t-528*sum(G)/period.

H returns after a lap. On regular P11 phase transitions the exact
one-step inequality is 1056*dx-528*g+Q'-Q>=96; on P12 it is >=11.
This removes the uneven per-phase center advance, not merely its average.
In particular a permanently separated P53 Opp9 wire with any
nonconstant body downstream is impossible; an intermediate interface
cannot repair the total velocity deficit. A sustained d=4/T36 first
off-nine front under the same P53 waveform is also too slow:
96*4<13*36. This conclusion is scoped to this very waveform and the
actual first off-nine front, not an alternate upstream port or nominal
collar cut. More generally the fixed P53 speed obstruction was already
established in ../p53-p3-speed-obstruction/README.md.

To allow phase slips, at each actual row select a phase label among
the 11 P29 and 12 P53 phases whose g,e equal the actual clock and
Opp9 port. For any proposed adjacent labels a,b, evaluate each
source trie leaf prefix using the original wireStepCore(e_a,g_a,e_b)
rather than its old next phase. For each legal output (dx,prefix)
take the minimum corrected target potential among leaves extending
prefix, and subtract the source potential. Add 1056*dx-528*g_a.
The minimum over all such source/target possibilities is a certified
lower bound *conditional on the supplied arithmetic data*, because an
actual window always extends the leaf prefix and true advance is >=
the prefix advance. Empty successor sets exclude the respective edge.
The K=5/K=6 change is harmless: lookup stops at a target leaf, and an
unresolved target subtree is bounded by its minimum over all leaves.

Exact JS evaluation of the two source tries, 23x23 phase pairs, gave:
- Regular P11 and P12 edges: minima exactly 96 and 11 respectively.
- All nonregular P11->P11 edges: global lower bound -12480.
- All nonregular P12->P12 edges: global lower bound -4697.
- All nonregular edges allowing both species: global lower bound -12480.
- Across all labels, corrected potentials lie in [-432,12240].
These arithmetic overlay results are not kernel-verified; reproduction
is specified in the companion phase-slip overlay source.

For a length T actual sequence with A regular P11 transitions, B regular
P12 transitions and S slips, summing yields

    1056*(x(T)-x(0))-528*G(T)+Q_T-Q_0 >= 96*A+11*B-12480*S.

The physical width identity bounds its left side above by
1056*(m(0)-x(0))+528+12672. Hence a persistent finite chain cannot use
only a sublinear number of phase slips, even if the slip times are
arbitrary and further collars have different velocities. For P53-only
labels the required asymptotic lower slip density is 1/428; for
P29-only labels it is 1/131; for mixed labels it is at least 11/12491.
These are necessary densities for the chosen labeling, NOT evidence
that phase slips at those densities can physically occur. A label
change with the same clock/port can count as a slip. They exclude
eventually periodic old schedules and increasingly sparse slip schedules.

## 4. Head and center cannot be independently clocked

At the genuine outer head l_0=0,h_0=g,d_0=1 on G. The first positive
q determines g from the actual incoming high carry: g=(q+h_1)/10
(integer quotient). On F its next coefficient is 2q+h_1; on G it
is q mod 10 +1. At the actual terminal, even requires l=h;
odd raw center c requires 0<=c<=18 even and floor((c+l)/10)=h.
On F retain parity, replace odd center c by 2*((c+l)%10).
On G an even input gains odd center 2d; an odd input gains an ordinary
pair (c+l)%10+d and becomes even. These are the original terminal
equations. The ring phase rule and the exact stock-length budget above
must be enforced together with these head/center recurrences, under
the one physical clock. A finite local seam cycle is not a full seed.

The constructive gate remaining is an actual larger-collar or
contact-regenerative transition with D<=G/2 and matching actual
head/center, or a different body or Opp9 waveform. The local GF slip
does not meet this gate; the short-collar obstruction identifies
why adding one or two cells cannot cure it. No proof of existence
is claimed. Lean 4.19 and official checker not available in this
session; Serotine registration rejected at agent limit. No uncompiled
Lean source, changed definitions, axioms or branches were introduced.

## 5. Stronger finite lifetime from the actual leading coefficient

No positive decimal word can have five consecutive F clocks: its positive
first pair q at least doubles at each F, and after four F clocks it is at
least 16, forcing G next. This provides a necessary head constraint even
without any periodic exterior assumption. More sharply, take q in 1..18
as a second finite state; allow high incoming bit b in {0,1}, require
g=floor((q+b)/10), and update q to 2q+b on F or q mod 10+1 on G.
This is exact for the true physical leading pair. Allowing arbitrary b is
a relaxation; every genuine head satisfies these edges.

The script now evaluates two products of the previously enumerated local
graph: with flat-run counter 0..4, and with the exact leading-pair state
1..18. It checks every vertex in topological order and computes the
longest path from any vertex. Both products are acyclic for all K<=2.
Exact output (states, edges, longest path in clocks):

    K=0 flat4:      180,    234,  9
    K=0 head:       648,    792,  8
    K=1 flat4:     4860,   2348, 15
    K=1 head:     17496,   9394, 13
    K=2 flat4:    92340,  43956, 19
    K=2 head:    332424, 174258, 16

Consequently, under the stated genuine halo and Opp9 persistence
hypotheses, the canonical collar must exceed width two or cease being
this interface within at most 17 clocks. This is stronger than the
asymptotic center-speed obstruction and uses a real physical head
constraint. The longest path is in a relaxation, not a claimed actual
17-clock trajectory. The local checks and both parity controls were
rerun after appending the head constraint. Executed source blob
6dcc06eadf2683c9f9cfbf0ad5d74e77ad421818, published in
f47341edfdfa9aa268e2d9cdee328254b12c58ef. Ring phase formulas were also
independently checked on all 108 ring/clock combinations. This remains
native arithmetic plus paper reasoning, not a Lean kernel receipt.
