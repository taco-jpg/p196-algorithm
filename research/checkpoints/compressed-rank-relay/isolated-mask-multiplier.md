# Isolated binary masks: actual scale-2 and scale-11 safe component

**Scope.** All results here are finite safe-component relations for the original decimal reverse-and-add operation. They establish neither repeatable scaling nor an unbounded component; in particular the scaled numeral need not belong to the initial mask family.

Let a mask be composed recursively of a zero center, a centered singleton S or adjacent asymmetric pair A, and mirrored equal pairs of chunks separated from the interior by at least four zeros. The physical outer pair must be S, and at least one A must occur. Read the binary integer E from the high end by replacing S by 1 and A by 10 (each mirrored A uses the same orientation). Let B use S=1, A=11 instead; B is a literal binary palindrome. Let m be the unexpanded mask width and n=99E.

For a chunk of width l (1 or 2), at each of the following roles it occupies a padded segment of width l+t. The locations of its least significant column are unchanged, so the gap shrinks by t; the global padded reflection swaps equal chunk kinds and uses that exact segment width. The outer S is full and makes every total width actual.

| numeral | t | S | A |
|---|---:|---:|---:|
| n | 1 | 99 | 990 |
| f(n) | 2 | 198 | 1089 |
| f²(n)=11n | 3 | 1089 | 10890 |
| 2n | 2 | 198 | 1980 |
| f(2n) | 3 | 1089 | 2871 |
| C=f³(n)=f²(2n) | 4 | 10890 | 20691 |
| M_c=990c B, 12≤c≤18 | 4 | 990c | 10890c |
| J=f(C)=f(M_c) | 4 | 20691 | 216711 |

Every adjacent arithmetic identity follows by adding each block's padded decimal reversal; for example width 5 gives 10890+09801=02871+17820=20691, and width 6 gives 020691+196020=216711, equalling the fold sums for 10890c throughout 12≤c≤18. This is not an assumption that multiplication commutes with reverse-and-add. In particular n is connected by actual safe directed edges to 2n, 11n, and each M_c in the undirected safe component. The actual widths progress m+1,m+2,m+3,m+4, with J width m+4. The initial n is nonpalindromic because its asymmetric chunks strictly increase its value over its reverse. All other rows are nonpalindromic by differing first and last digits. The Lean proof allows arbitrary numbers of chunks, gaps, centers and arbitrary mask width using the same recursive definition for every role.

## Verification

- `IsolatedMaskMultiplier.lean` exact blob `388072eb6b72e990806293cc6631413bbc7eefcb`. Independently replayed Lean 4.19 strict and official lean4checker; seven endpoints, only propext and Quot.sound.
- `isolated-mask-multiplier.js` exact blob `451e53c2c06e7f2fc263cc07d403c25a98c64290`. Standalone literal replay: PASS 120 recursive masks, 1680 safe rows, 840 repicks.
- Example E=10000100000000001000001 gives n=990009900000000099000099; f²(n)=10890108900000001089001089; f(2n)=10890028710000000287101089; C=108900206910000002069110890. Each c repick shares the true next J.
