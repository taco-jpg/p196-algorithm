# Compressed rank relay: literal K and 30K

For j ≥ 0 define X = 10^(j+1), P = 10^(j+2), R = 10^(j+3). The ordinary rank parameter is r = j+3. Set

    K(j) = (R−1)(P−1)
    S(j) = 11 X (R−1).

The checked theorem states, using the original numerical reverse-and-add and palindrome definitions,

    step (K j) = S j
    ¬ Palindrome (K j)
    ¬ Palindrome (S j)
    orbit (30*K j) 3 = S (j+1)
    ∀ t ≤ 3, ¬ Palindrome (orbit (30*K j) t).

No altered folded equality is used. The first equality reaches the actual pure factor target, and the second is a literal three-clock path, not a common-fold surrogate.

## Arithmetic certificate

In X notation the four numbers along the 30K path are

    C0 = 30000 X² − 3300 X + 30
    C1 = 33000 X² − 2530 X + 22
    C2 = 55000 X² + 4950 X − 55
    C3 = 110000 X² − 110 X = S(j+1).

Their genuine decimal templates (juxtaposition denotes concatenation of padded blocks) are

    K  = 9^(j+1) 89 0^(j+1) 1
    C0 = 2 9^(j+1) 67 0^(j+1) 30
    C1 = 32 9^j 747 0^j 22
    C2 = 55 0^j 494 9^j 45
    S  = 10 9^(j+1) 89 0^(j+1).

The module defines a generic bounded decimal block pack; its exact fixed-width reversal follows from the original repository's `reverse_blocks`. A separate full-width predicate shows the top block is genuinely canonical and makes the ordinary `reverse10` equal the padded reversal, including trailing zeros. This proves full leading/terminal width for every input and target.

For variable arithmetic, the proof uses balanced quadratic identities, e.g. writing x=10^j,

    C1 + 25300x = 3300000x² + 22,
    rev(C1) + 77 = 2200000x² + 74800x.

Together their sum is exactly C2. All other steps and nonpalindrome tests use the corresponding exact ordinary reversals, with no finite horizon or bounded j assumption.

## Scope and replay

Lean 4.19, warnings-as-errors, standard axioms only, no sorry/admit/native_decide. Import the existing `P196.RenewalSourceObstructions.SourceRigidity.Padded` dependency closure. Independently hash-matched strict compilation and official kernel replay returned exit 0 for exact source blob `0ad15817952104d8324601507c50724a422ed291`. The five printed endpoints (`compressed_links`, `step_K`, `step_0`, `step_1`, `step_2`) use only `propext, Classical.choice, Quot.sound`.

The known graph-theoretic unbounded-component criterion would complete the proof if actual safe connections `K_j ↔ 30K_j` were established along an unbounded chain of ranks. This module supplies the two genuine directed legs only; it does **not** prove that missing connection or existence of any decimal Lychrel number.


## Independent 179K rank-two relay

For j ≥ 0 write w=j+4, H=10^w. The companion checked module establishes

    orbit (179*K (j+1)) 5 = S (j+3)
    ∀ t ≤ 5, ¬ Palindrome (orbit (179*K (j+1)) t).

The literal values along this five-clock path are

    179(H−1)(H/10−1)
    115H²−66H+50
    165H²+374H−539
    330H²−253H+22
    550H²+495H−55
    1100H²−11H.

All are original numeric iterates. The first three steps use independent true-width block reversal (literal inputs of widths 2w+2, 2w+3, 2w+3). The last two reuse the verified C1/C2 balances at shifted rank. Thus the actual calendar is GFFFG, with genuine endpoint S1(w+2,gap2).

`CompressedRankRelay179.lean`, exact blob `48cffc964978dee038ece223a4345b8b8116427e`: independent strict Lean 4.19 and official kernel replay both returned exit 0; the four printed endpoints use standard axioms `propext, Classical.choice, Quot.sound`. This module supplies another actual rank-gain leg, not the missing link from K itself to 179K. There is still no all-time conclusion.

## Independent-gap rank transfer

Set b=j+2≥2, a=b+k+2 (k≥0), T=10^b, H=10^a. Define K(a,b)=(H−1)(T−1) and S(a,b)=11(T/10)(H−1). The independently verified `IndependentGapRankRelay.lean` proves the original numerical identities

    step K(a,b) = S(a,b)
    orbit (30*K(a,b)) 3 = S(a,b+2)
    ∀ t≤3, ¬ Palindrome (orbit (30*K(a,b)) t).

The original K and S endpoints are also nonpalindromic. This transfer increases the smaller exponent by two while holding a fixed; it does not assert a link from K(a,b) to 30*K(a,b).

The proof first establishes the general true-width factor reversal. For d>0 and 0<U<10^(d+e), with U−1 having exactly d digits,

    reverse10 ((10^(d+e)−1)*U)
      = (10^(d+e)−1)*(10^d−paddedReverse d (U−1)).

It then normalizes 30K into four genuine digit blocks, with widths 2,b,a−b,b:

    29 | T−31 | 10^(a−b)−30 | 30.

The exact original reverse gives (H−1)(3T+8). The successive literal values are therefore

    (H−1)(33T−22)
    (H−1)(55T+55)
    (H−1)110T = S(a,b+2).

The necessary width inequalities for the two intermediate factor reversals are proved for all b≥2 and a≥b+2, including the minimum-gap boundary. No fixed horizon sampling is used in these algebraic identities.

Exact source blob `e556e902dc63b6d54b54f3f220d740ec01613177` independently passed strict Lean 4.19 and official kernel replay; the printed endpoints `reverse_factor`, `step_Kgap`, and `independent_gap_relay` use only `propext, Quot.sound`. This is a finite safe path for every parameter choice, not a proof of recurrence or an unbounded safe component.

## Cyclotomic minus-to-plus rank exchange

For every p=j+3≥3, set P=10^p and

    N = 11(P²−1)(P−1)²
    M = 110(P−1)(P³+1).

The exact original step is `step N = M`; both N and M are nonpalindromic. The proof uses the actual decimal/base-P blocks of N,

    10 | P−22 | 0 | 21 | P−11

with top width 2 and all lower widths p. Reversal, with actual canonical leading width, gives

    N = 11P⁴−22P³+22P−11
    reverse10 N = 99P⁴−88P³+88P−99,

so their sum factors exactly using
`(P²−1)(P²−P+1)=(P−1)(P³+1)`.
Nonpalindromicity follows from the exact reversal inequality for N and the positive trailing-zero test for M. This is a genuine rank 2p minus factor to rank 3p plus factor bridge, not a claim that the plus class returns to a larger minus source.

`CyclotomicRankBridge.lean`, exact SHA `ba3d6bbc91339deee6860b3a5ffa14c36589ad82`, was independently hash-matched, compiled under strict Lean 4.19, and replayed with the official kernel checker (both exit 0). All four printed endpoints `cyclotomic_bridge`, `step_old`, `safe_old`, `safe_new` have only `propext, Quot.sound`. The general palindromic coefficient extension and any reciprocal rank-growth construction are not included in this module.
