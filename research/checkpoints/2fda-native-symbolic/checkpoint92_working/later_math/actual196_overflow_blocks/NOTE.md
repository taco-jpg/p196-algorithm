# Actual196 overflow frontier: the complete earlier coefficient word

Status: source-only; independent review and original strict verification pending.
This is a continuation of Actual196OverflowImage, not a returning-cap theorem.

## New complete-word restriction

Take actual canonical digits d at ordinary time k, with complete width L.
If the actual computed second addition overflows and orbit(196,k+2) is a
palindrome, then the entire earlier mirrored coefficient word

    q_0,q_1,...,q_(L-1), where q=columnSum(d,L),

is a finite concatenation of the following blocks:

    [0]
    [5,10,5]
    [5,15] ++ replicate(m,9) ++ [15,5], for arbitrary m>=0.

The number of blocks and each exponent m are unbounded. The result is not a
fixed-prefix statement or a bounded sample. It retains the same canonical
digits, original mirrored coefficients and ordinary indices as the preceding
whole-word image theorem. Symmetry and odd-centre parity remain in its
Admissible premise, obtained from the actual canonical witness.

## Seven actual transitions

The spatial state records the consecutive carry pair(c_i,c_(i+1)).
The complete local equations leave exactly these edges:

| Initial carry pair | Source coefficient | Next carry pair |
|---|---:|---|
| 00 | 0 | 00 |
| 00 | 5 | 01 |
| 01 | 10 | 10 |
| 01 | 15 | 11 |
| 11 | 9 | 11 |
| 11 | 15 | 10 |
| 10 | 5 | 00 |

These are derived from actual ImageRows and spatial_recurrence, not chosen
inlets. In particular, a zero target cannot leave the pair10.

Actual c_0=c_1=0 proves the initial state. Actual q_(L-1)=5,
c_(L-1)=1 and c_L=0 justify the last10--5-->00 edge. The terminal state is
therefore reached through the original final coefficient; no value of q_L
or carry at L+1 is read or assigned.

A walk leaving00 either takes one0 loop, or starts with5. After that5,
coefficient10 forces the short10,5 finish; coefficient15 enters an arbitrary
run of9 loops, followed by the forced15,5 finish. Strong induction on the
whole finite word gives the displayed block factorization. A separate
induction proves the exact converse for this seven-edge spatial walk.

## Precise converse boundary

Blocks(xs) iff ClosedSpatialWalk(xs) is proved for the abstract seven-edge
walk. The physical endpoint proves that a genuine0/11 image has such a walk,
hence Blocks(word(q,0,L)).

No converse from an arbitrary Blocks word to an actual196 occurrence is
claimed. An arbitrary word in the grammar also need not satisfy canonical
symmetry or odd-centre parity. Those physical obligations are retained at
the actual-image endpoints, not supplied by the grammar alone.

## Comparison with existing actual-first-hit work

The exact FirstHitReduction source0551f3f0 was read. It already keeps a
same-orbit first hit, complete nongrowth bound, and nonfullA/remainingB
overflow prefix alternatives with exact genuine predecessor witnesses and
width constraints. This source does not reproduce those reductions, their
finite110 boundary, or an exclusion of any A/B family.

The new statement concerns all positions of the immediately earlier
coefficient word. The short/long spatial blocks are explicitly given above;
their names are not assertions that they are identical to every existing
ZeroGapA/ZeroGapB parameterization.

The separate serotine13 suffix arithmetic was also checked at its README
boundary. Its four-state grammar belongs to a later three-stage
centre/suffix calculation. Its reported verification and unresolved
dependency qualifications are left intact; no theorem acceptance is
transferred from that checkpoint to this source.

## Why this is relevant, and what is still absent

The long blocks are genuine neutral-nine segments of the actual earlier
word, rather than a numerically unrelated template chosen for convenience.
Thus a hypothetical overflowing palindrome supplies exact physical pieces
on which a future inverse-history or cap-extraction argument could operate.

The present walk closes in digit position, not in ordinary iteration time.
Its return to00 does not imply a304-step cap return, a regenerative temporal
cycle, arbitrary backward depth, or a new actual196 entry. There is no
theorem that every such actual word contains an eight-bulk return or that
the whole actual196 orbit avoids this grammar. That is still the logical
bottleneck.

No new finite seed examples, ordinary-orbit computations, proof reruns,
accepted-object rebuilds or gate changes were used. The earlier121
restriction is separate and remains conditional; neither result is a
conjecture verdict.

## Source inventory

P196.Actual196OverflowBlocks imports only the pending
P196.Actual196OverflowImage. It contains four inductive types, thirteen
theorems (ten private, three public), and three printed public endpoints:
blocks_iff_closed_walk, zeroEleven_source_blocks, and
actual196_overflow_source_blocks.

Author audit:28 source/API/mathematical checks and152 scalar assignments,
with exactly7 retained local edges. This is not an independent review,
Lean execution or imported axiom audit.
