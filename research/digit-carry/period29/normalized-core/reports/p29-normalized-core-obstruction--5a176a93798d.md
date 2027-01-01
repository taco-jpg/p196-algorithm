# P29 normalized-center noncollision: exact exhaustive arithmetic, not kernel replay

Scope: a fixed genuine P29 exterior has clock phases
`g = 00001110001` and opposite-nine entering-low bits
`l = 00111010011` (indexed from phase 0). If a physical
inner suffix continues to be attached at an opposite-nine cut of this
exterior at every clock, its normalized padded integer is K=W for l=1,
K=10^M-1-W for l=0; M is the true remaining full decimal width.
Set Y=K+rev_M(K)+1. The required original outgoing carry is equivalent
to Y<10^M. At F the next normalized value is Y if l is unchanged,
10^M-1-Y otherwise; at G, l necessarily flips and the latter value
is embedded at width M+1. This follows directly by complementing all
digits/carries of the suffix when l=0. This does NOT constrain
the actual orbit after its exterior ceases to be P29.

## Exact peel
If normalized outer digits sum to 9, write K=a*10^(M-1)+10U+b,
a+b=9. Then Y=9*10^(M-1)+10(U+rev_(M-2)(U)+1).
Thus overflow is equivalent to overflow of the peeled inner value.
For F same/flip, peeled outputs commute with addition/complement.
For G, the next outer leading zero and trailing nine peel too,
leaving exactly the growth image of the peeled suffix. More explicitly,
the first old outer pair has total 9, the new outer digits are
0 and 9 or 0 and its complement digit depending on the entering
carry; the folded raw q=9 loop is preserved by the original transition
with normalized opposing bits. The direct arithmetic identity is:
10^M-1-Y=10(10^(M-2)-1-(U+rev_(M-2)(U)+1))+9;
at width M+1 its first and last digits are 0 and 9.
Remove all outer pairs summing to 9 in every row. The resulting
effective core has positive width on any infinite noncollision path,
and when it has any ordinary pair its first raw sum is <9;
a first >9 forces carry out regardless of the remaining digits.

## Exact finite strip abstraction
For an effective core with >=r pairs, let q_0...q_(r-1)
be its exposed ordinary raw digit sums. They range 0..18,
with q_0<9. Compute the normalized low digits B left-to-right
from entering carry 1. Compute high digits A in reverse order
from either possible unknown high carry at the inner strip cut.
Reject a high carry out of 1 at the outer cut.
At F the first r emitted pair sums are A_i+B_i if no flip,
18-A_i-B_i if flip. At G they are 9-B_0 and
18-A_(i-1)-B_i (i>=1). All are original digit arithmetic.
Remove the j leading 9s among these r emissions. If the next
exposed sum >9, reject. Restore r strip entries by arbitrary unknown
inner sums, subject to first <9. The edge weight w=g-2j
is an upper bound on actual effective width increment
(additional peeled pairs beyond the strip only decrease it).
An actual trajectory whose effective width remains >=2r induces
an edge at every clock, even if the source true center changes.

For r=5 there are 9*19^4=1,172,889 possible strip states per
phase, 12,901,779 total. Exact max-plus recurrence starts with
all phase-0 states of weight 0, and takes maxima over the two
possible high carries and all hidden suffix digits. The implementation
uses a prefix trie maximum, equivalent to explicit enumeration.
At 88 clocks the maximum is 0, at 99 clocks it is -2.
The latter window is nine complete P29 periods. Therefore any
trajectory staying >=10 width on every clock loses at least two
effective digits during every consecutive aligned 99-clock window,
which is impossible indefinitely. Every infinite noncollision
trajectory revisits width<=9 infinitely often.

Reference exact exhaustive implementation:
`p29_stripwidth_fixed.cpp`, Git blob
`cbaf38b4e2a48cdfdf57e09c816f69dbf1502453`;
run `./p29_stripwidth_fixed 5 99`.

## Small effective cores
A small core is its list of ordinary raw sums (first <9 if nonempty),
and absent even center or even raw odd-center sum 0,2,...,18.
Width=2*length+p. These data suffice deterministically: normalize
low digits with incoming low1, start reflected carries at the true
middle (same central carry for even, normalized center for odd).
Reject reflected carry out1. Emit F or G using exact above
formulas, including the last pair and true center. Strip leading
9s. This gives the exact deterministic normalized core transition.
Width0 has collision, and every first raw sum >9 dies before
its next clock.

There are exactly 7,884,481 small phase/core states width<=9.
The exact deterministic memoized search visits all of them,
marking every finite dying path. If a small state reappears on
the current path it reports a cycle; it never does. It also aborts
rather than assume safety if a wide excursion exceeds 500 clocks
or width64. Completed summary: 5,522,117 root paths,
19,758,705 true steps, maximum width17, maximum wide excursion10.
Each root dies or merges into a previously proved dying trajectory.

Reference `p29_exact_core.cpp`, Git blob
`f65b8ad90d305fedf9451d9553f86324b2d1457a`.
The absence of cycles here plus unavoidable repeated small visits
rules out every finite initial normalized core with infinite
noncollision.

This is a mathematically exact finite-computation proof of the normalized
arithmetic obstruction. The C++ data are NOT yet Lean kernel checked;
the original physical adapter has not been recovered into Lean
after runtime reset, and no no-finite-DFA or literal196 conclusion
follows from excluding one exterior calendar.
