# Adversarial folded head / true-center suffix game

Status: **computed empty fixed points for this particular abstraction; not a decimal-existence proof, not a Lean theorem.**

Base reviewed: main 11220fcb0ec71b112e02d79357b50675ccfc1188. The original definitions in lean/P196/Foundations/LychrelDigitSums.lean (reverse10, step, orbit, IsLychrel, DecimalLychrelExistence) are unchanged. The new code is independent of strict-GF finite-mask synthesis, WQO backward-cover CEGAR, and fixed-period cap search.

## Arithmetic and soundness scope

Write the actual width as L=2m or 2m+1. The folded column q_i is the sum of the two physical digits at positions i and L-1-i, outside inward, i=0,...,m-1. Retain H head columns, K terminal columns, and the actual center c (0..9 for odd width; sentinel 10 for even width). Require a gap of at least one pair. This condition is preserved because width never decreases. The quotient uses q_0 in 1..18, all other q_i in 0..18.

Let f(q,b)=floor((q+b)/10). If l_i is the low incoming carry and h_i the high outgoing carry, then

    l_0=0, l_(i+1)=f(q_i,l_i), h_i=f(q_i,h_(i+1)),
    a_i=(q_i+l_i) mod 10, b_i=(q_i+h_(i+1)) mod 10.

At the true center h_m=l_m for even width and h_m=f(2c,l_m) for odd width. The odd central output digit is a_m=(2c+l_m) mod 10. Growth is g=h_0.

F (g=0) outputs the pairs a_i+b_i, with an unchanged parity and the correct central digit. G (g=1) outputs head pair a_0+1 and later pairs a_i+b_(i-1). An even input becomes odd with center b_(m-1). An odd input becomes even with the extra pair a_m+b_(m-1). These equations follow directly from original decimal addition with one leading carry, including the shift of the high digit by one physical position.

The abstract game allows both values for the unknown carry from the middle into the head, and both values for the unknown carry from the middle into the suffix. For even-to-odd growth, it additionally permits every decimal high output digit from the immediately preceding, unretained column. This is an overapproximation: every physical successor is included. It is intentionally not an assumption that the middle is physically arbitrary at each subsequent time.

Two elementary whole-word safety tests strengthen direct mismatches in retained pairs:

* F output is palindromic iff the original raw symmetric column sums are all <=9. Indeed, palindrome and symmetry force the incoming and outgoing carries at mirrored columns to agree separately (the two terms in c_i-10*c_(i+1) uniquely determine their bits). With both boundary carries zero this gives c_(i+1)=c_(i-1), hence all carries zero. Conversely, no carries gives symmetric output.
* G output is palindromic iff q_0=11, every folded column belongs to {0,11}, and the old center is zero if present. Necessity: a_0=1 forces q_0=11 under growth. Inductively, for q_(i-1) in {0,11}, l_i=q_(i-1)/11. Equality a_i=b_(i-1) forces q_i mod 10=h_i. Carry consistency forces q_i=0 when h_i=0 and q_i=11 when h_i=1. The same argument at an odd true center forces 2c=0 (11 is odd). Conversely, the carry resets for 0 and 11 give all the required shifted mirror equalities, including the terminal pair.

Thus the implementation marks an edge safe when it has a guaranteed nonpalindromic output (known column outside the corresponding bad set, any known nonzero carry for F, or a retained physical digit mismatch). The unknown middle may have additional witnesses not represented by the safety test. An all-successor-closed nonempty subset of these safe abstract edges, with a nonpalindromic physical starting realization, would imply an actual Lychrel seed by induction. Empty results exclude only this particular universally quantified abstraction with this safety test, not all abstractions or all actual seeds.

## Reproduction

    g++ -O3 -std=c++17 head_center_game_exact_bad.cpp -o game
    for args in '1 1' '2 1' '3 1' '4 1' '1 2' '2 2' '3 2' '1 3' '2 3' '1 4'; do ./game $args; done

The arguments are K, H. The implementation starts with every abstract state and deletes any state with an unsafe edge or a successor already deleted. In-place deletion is sound by monotonicity: an invariant contained in the starting universe cannot lose its first state. A full sweep with no removals is the greatest fixed point; here every completed case reached zero.

| K | H | initial states | deleting sweeps | surviving states |
|---:|---:|---:|---:|---:|
| 1 | 1 | 3,762 | 5 | 0 |
| 2 | 1 | 71,478 | 6 | 0 |
| 3 | 1 | 1,358,082 | 8 | 0 |
| 4 | 1 | 25,803,558 | 9 | 0 |
| 1 | 2 | 71,478 | 5 | 0 |
| 2 | 2 | 1,358,082 | 8 | 0 |
| 3 | 2 | 25,803,558 | 9 | 0 |
| 1 | 3 | 1,358,082 | 8 | 0 |
| 2 | 3 | 25,803,558 | 9 | 0 |
| 1 | 4 | 25,803,558 | 12 | 0 |

These are exact integer computations in the local C++ execution environment. No Lean executable was available. No independent kernel check is claimed. No finite-orbit survival claim was used as proof.

## Next mathematical implication

Increasing uncorrelated endpoint radii alone is not a promising strategy. Preserve the dependence of middle cut ports across time, or use an order-sensitive global resource. The separate checkpoint ordered-residue-signed-carry-potential pursues the latter by telescoping exact signed carry differences.
